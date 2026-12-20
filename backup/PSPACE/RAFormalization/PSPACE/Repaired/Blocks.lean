import RAFormalization.Trace

namespace RA.PSPACE.Repaired

/-- Compile fixed nonempty operation sequences to single-operation edges.
Intermediate states remember the chosen block and the next operation. -/
structure Program (Q B T R : Type) where
  initial : Q
  source : B → Q
  target : B → Q
  ops : B → List (Op T Unit R)

inductive Cursor (Q B : Type) where
  | ready (q : Q)
  | inside (b : B) (offset : Nat)

namespace Program

variable {Q B T R A : Type} (P : Program Q B T R)

private def cursor (b : B) (i : Nat) : Cursor Q B :=
  if i = 0 then .ready (P.source b)
  else if i < (P.ops b).length then .inside b i else .ready (P.target b)

inductive Edge : Cursor Q B → Op T Unit R → Cursor Q B → Prop where
  | op (b : B) (i : Nat) (h : i < (P.ops b).length) :
      Edge (P.cursor b i) (P.ops b)[i] (P.cursor b (i+1))

def machine : Machine (Cursor Q B) T Unit R := ⟨.ready P.initial, P.Edge⟩

/-- A block can run with any payload list whose operations match its script. -/
theorem block_path (b : B) {xs : List (Input T Unit R A)}
    (ops : xs.map Prod.fst = P.ops b) (nonempty : 0 < (P.ops b).length) :
    Path P.machine (.ready (P.source b)) xs (.ready (P.target b)) := by
  have len : xs.length = (P.ops b).length := by rw [← ops, List.length_map]
  have suffix (left : Nat) : ∀ i, left + i = (P.ops b).length →
      Path P.machine (P.cursor b i) (xs.drop i) (.ready (P.target b)) := by
    induction left with
    | zero =>
      intro i hi
      have done : i = (P.ops b).length := by omega
      have ni : i ≠ 0 := by omega
      have drop : xs.drop i = [] := List.drop_eq_nil_of_le (by omega)
      rw [drop]
      simpa [cursor, ni, ← done] using
        (Path.nil (.ready (P.target b)) : Path P.machine _ ([] : List (Input T Unit R A)) _)
    | succ left ih =>
      intro i hi
      have more : i < (P.ops b).length := by omega
      have ix : i < xs.length := by omega
      have op : xs[i].1 = (P.ops b)[i] := by simp [← ops]
      have pair : xs[i] = ((P.ops b)[i], xs[i].2) := Prod.ext op rfl
      rw [← List.getElem_cons_drop_succ_eq_drop ix, pair]
      exact .cons (.op b i more) (ih (i+1) (by omega))
  simpa [cursor] using suffix (P.ops b).length 0 (by omega)

private def unitInputs (b : B) : List (Input T Unit R Unit) :=
  (P.ops b).map fun op => (op,())

private theorem block_prefix (b : B) (i : Nat) (hi : i ≤ (P.ops b).length) :
    Path P.machine (.ready (P.source b)) ((P.unitInputs b).take i) (P.cursor b i) := by
  induction i with
  | zero => simpa [cursor] using (Path.nil (.ready (P.source b)) : Path P.machine _ ([] : List _) _)
  | succ i ih =>
    have lt : i < (P.ops b).length := by omega
    have idx : i < (P.unitInputs b).length := by simpa [unitInputs] using lt
    have get : (P.unitInputs b)[i] = ((P.ops b)[i],()) := by simp [unitInputs]
    rw [List.take_succ_eq_append_getElem idx, get]
    exact (ih (by omega)).append (.cons (.op b i lt) (.nil _))

/-- Finite block and register enumerations give a finite register machine
if the entry of each block can be reached. -/
theorem machine_wellFormed (blocks : List B) (allBlocks : ∀ b, b ∈ blocks)
    (regs : List R) (allRegs : ∀ r, r ∈ regs)
    (reach : ∀ b, ∃ xs : List (Input T Unit R Unit),
      Path P.machine P.machine.initial xs (.ready (P.source b))) : P.machine.WellFormed := by
  refine ⟨⟨regs, allRegs⟩, ⟨[()], by simp⟩, ?_, ?_⟩
  · refine ⟨blocks.flatMap (fun b => List.ofFn fun i : Fin (P.ops b).length =>
      (P.cursor b i, (P.ops b)[i.val], P.cursor b (i.val+1))), ?_⟩
    intro q op s
    constructor
    · intro e
      change P.Edge q op s at e
      cases e with
      | op b i hi =>
        exact List.mem_flatMap.mpr ⟨b, allBlocks b, List.mem_ofFn.mpr ⟨⟨i,hi⟩, rfl⟩⟩
    · intro h
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp h
      obtain ⟨i, eq⟩ := List.mem_ofFn.mp hb
      cases eq
      exact .op b i i.isLt
  · intro q op s e
    change P.Edge q op s at e
    cases e with
    | op b i hi =>
      obtain ⟨xs,p⟩ := reach b
      exact ⟨xs ++ (P.unitInputs b).take i, p.append (P.block_prefix b i (by omega))⟩

variable [DecidableEq R]

private def invariant (I : Q → (R → A) → List (Event T Unit A) → Prop)
    (c : Cursor Q B) (mem : R → A) (es : List (Event T Unit A)) : Prop :=
  match c with
  | .ready q => I q mem es
  | .inside b i =>
    ∃ old pre, ∃ (xs : List (Input T Unit R A)), I (P.source b) old pre ∧
      xs.map Prod.fst = (P.ops b).take i ∧ mem = replay old xs ∧ es = pre ++ events old xs

private theorem invariant_step (I : Q → (R → A) → List (Event T Unit A) → Prop)
    (full : ∀ b mem es (xs : List (Input T Unit R A)), I (P.source b) mem es →
      xs.map Prod.fst = P.ops b → I (P.target b) (replay mem xs) (es ++ events mem xs))
    {c d : Cursor Q B} {op : Op T Unit R} {mem : R → A} {es : List (Event T Unit A)}
    (e : P.Edge c op d) (h : P.invariant I c mem es) (v : A) :
    P.invariant I d (execute mem (op,v)) (es ++ events mem [(op,v)]) := by
  cases e with
  | op b i hi =>
    have before : ∃ old pre, ∃ (xs : List (Input T Unit R A)), I (P.source b) old pre ∧
        xs.map Prod.fst = (P.ops b).take i ∧ mem = replay old xs ∧ es = pre ++ events old xs := by
      by_cases hz : i = 0
      · subst i
        exact ⟨mem, es, [], by simpa [cursor, invariant] using h, rfl, rfl, by simp [events]⟩
      · simpa [cursor, invariant, hz, hi] using h
    obtain ⟨old, pre, xs, hinv, hops, rfl, rfl⟩ := before
    let ys := xs ++ [((P.ops b)[i],v)]
    have ops : ys.map Prod.fst = (P.ops b).take (i+1) := by
      simp only [ys, List.map_append, List.map_cons, List.map_nil, hops, List.take_succ_eq_append_getElem hi]
    have changes : replay old ys = execute (replay old xs) ((P.ops b)[i],v) := by simp [ys, replay]
    rw [← changes, List.append_assoc, ← events_append]
    by_cases more : i+1 < (P.ops b).length
    · simp only [cursor, Nat.add_one_ne_zero, more, ↓reduceIte, invariant]
      exact ⟨old, pre, ys, hinv, ops, rfl, rfl⟩
    · have eq : ys.map Prod.fst = P.ops b := by rw [ops, List.take_of_length_le (by omega)]
      simpa [cursor, invariant, more] using full b old pre ys hinv eq

/-- The last, possibly unfinished block of a path is exposed to the caller
as a prefix of that block's operation list. -/
private theorem path_invariant (I : Q → (R → A) → List (Event T Unit A) → Prop)
    (full : ∀ b mem es (xs : List (Input T Unit R A)), I (P.source b) mem es →
      xs.map Prod.fst = P.ops b → I (P.target b) (replay mem xs) (es ++ events mem xs))
    {c d : Cursor Q B} {xs : List (Input T Unit R A)} (p : Path P.machine c xs d)
    (mem : R → A) (es : List (Event T Unit A)) (h : P.invariant I c mem es) :
    P.invariant I d (replay mem xs) (es ++ events mem xs) := by
  induction p generalizing mem es with
  | nil => simpa [replay, events]
  | @cons c c' d op v xs e _ ih =>
    have hn := P.invariant_step I full e h v
    have next := ih _ _ hn
    have obs := events_append mem [(op,v)] xs
    change events mem ((op,v) :: xs) = events mem [(op,v)] ++ events (execute mem (op,v)) xs at obs
    rw [List.append_assoc, ← obs] at next
    exact next

theorem path_summary (I : Q → (R → A) → List (Event T Unit A) → Prop)
    (full : ∀ b mem es (xs : List (Input T Unit R A)), I (P.source b) mem es →
      xs.map Prod.fst = P.ops b → I (P.target b) (replay mem xs) (es ++ events mem xs))
    {d : Cursor Q B} {xs : List (Input T Unit R A)} (p : Path P.machine P.machine.initial xs d)
    (mem : R → A) (initial : I P.initial mem []) :
    (∃ q, I q (replay mem xs) (events mem xs)) ∨
      ∃ b old pre ys i, I (P.source b) old pre ∧
        ys.map Prod.fst = (P.ops b).take i ∧ events mem xs = pre ++ events old ys := by
  have h := P.path_invariant I full p mem [] initial
  cases d with
  | ready q => exact .inl ⟨q, h⟩
  | inside b i =>
    obtain ⟨old, pre, ys, hi, hs, _, es⟩ := h
    exact .inr ⟨b, old, pre, ys, i, hi, hs, es⟩

end Program
end RA.PSPACE.Repaired
