import RAFormalization.PSPACE.Repaired.Blocks
import RAFormalization.PSPACE.Repaired.Ring

namespace RA.PSPACE.Repaired

structure DFA (Alphabet : Type) where
  size : Nat
  initial : Fin size
  step : Fin size → Alphabet → Fin size
  accept : Fin size → Bool

def DFA.Accepts (D : DFA Alphabet) (w : List Alphabet) : Prop :=
  D.accept (w.foldl D.step D.initial) = true

abbrev DState (D : DFA Alphabet) := Sum (Fin D.size) Bool
private abbrev final : DState D := .inr true
private abbrev sink : DState D := .inr false
private abbrev start (D : DFA Alphabet) : DState D := .inl D.initial

def transition (D : DFA Alphabet) : DState D → Option Alphabet → DState D
  | .inl q, some a => .inl (D.step q a)
  | .inl q, none => if D.accept q then final else sink
  | .inr _, _ => sink

def run (D : DFA Alphabet) (w : List (Option Alphabet)) : DState D := w.foldl (transition D) (start D)

private theorem run_snoc (D : DFA Alphabet) (w : List (Option Alphabet)) (a : Option Alphabet) :
    run D (w ++ [a]) = transition D (run D w) a := by simp [run, List.foldl_append]

/-- One common terminal-marker encoding is shared by all automata. -/
theorem normalized_intersection {Alphabet : Type} {n : Nat} (D : Fin n → DFA Alphabet) (hn : 0 < n) :
    (∃ w, ∀ i, run (D i) w = final) ↔ ∃ w, ∀ i, (D i).Accepts w := by
  have encoded (d : DFA Alphabet) (w : List Alphabet) (q : Fin d.size) :
      (w.map some).foldl (transition d) (.inl q) = .inl (w.foldl d.step q) := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => exact ih (d.step q a)
  have final_iff (d : DFA Alphabet) (w : List Alphabet) :
      run d (w.map some ++ [none]) = final ↔ d.Accepts w := by
    rw [run_snoc, run, encoded]
    simp [DFA.Accepts, transition]
  have shape (d : DFA Alphabet) (q : Fin d.size) (w : List (Option Alphabet))
      (h : w.foldl (transition d) (.inl q) = final) : ∃ u : List Alphabet, w = u.map some ++ [none] := by
    have stuck (rest : List (Option Alphabet)) : rest.foldl (transition d) sink = sink := by
      induction rest with
      | nil => rfl
      | cons a rest ih => exact ih
    induction w generalizing q with
    | nil => cases h
    | cons a rest ih =>
      cases a with
      | some a =>
        obtain ⟨u, eq⟩ := ih (d.step q a) h
        exact ⟨a :: u, by simp [eq]⟩
      | none =>
        cases rest with
        | nil => exact ⟨[], rfl⟩
        | cons b rest =>
          have eq : transition d (transition d (.inl q) none) b = sink := by
            cases hq : d.accept q <;> simp [transition,hq]
          change rest.foldl (transition d) (transition d (transition d (.inl q) none) b) = final at h
          rw [eq, stuck] at h
          cases h
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨u, rfl⟩ := shape (D ⟨0,hn⟩) _ w (h ⟨0,hn⟩)
    exact ⟨u, fun i => (final_iff (D i) u).mp (h i)⟩
  · rintro ⟨w, h⟩
    exact ⟨w.map some ++ [none], fun i => (final_iff (D i) w).mpr (h i)⟩

inductive Register (D : Fin n → DFA Alphabet) where
  | nul
  | dfa (i : Fin n) (q : DState (D i))

private theorem dfa_eq {D : Fin n → DFA Alphabet} {i : Fin n} {p q : DState (D i)} :
    Register.dfa i p = (Register.dfa i q : Register D) ↔ p = q := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    rfl

instance {D : Fin n → DFA Alphabet} : DecidableEq (Register D)
  | .nul, .nul => isTrue rfl
  | .nul, .dfa _ _ | .dfa _ _, .nul => isFalse (by intro h; cases h)
  | .dfa i p, .dfa j q =>
    if eq : i = j then by
      subst j
      exact if same : p = q then isTrue (dfa_eq.mpr same) else isFalse (fun h => same (dfa_eq.mp h))
    else isFalse (by intro h; cases h; exact eq rfl)

private def allStates (d : DFA Alphabet) : List (DState d) :=
  final :: sink :: (List.finRange d.size).map Sum.inl

private theorem mem_allStates (q : DState d) : q ∈ allStates d := by
  cases q with
  | inl q =>
    have hm : q ∈ List.finRange d.size := List.mem_ofFn.mpr ⟨q,rfl⟩
    simp [allStates, hm]
  | inr b => cases b <;> simp [allStates]

private def indices (i : Fin n) : Fin n := ⟨next n i, next_lt i.isLt⟩

private def previous (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1, by split <;> have := i.isLt <;> omega⟩

@[simp] private theorem next_previous (i : Fin n) : indices (previous i) = i := by
  apply Fin.ext
  simp [indices, previous, next]
  have := i.isLt
  split <;> (try split) <;> omega

@[simp] private theorem previous_next (i : Fin n) : previous (indices i) = i := by
  apply Fin.ext
  simp [indices, previous, next]
  have := i.isLt
  split <;> (try split) <;> omega

inductive Phase (Alphabet : Type) where
  | boot
  | init (i : Nat)
  | main
  | shift (a : Option Alphabet) (i : Nat)
  | done

inductive Block (D : Fin n → DFA Alphabet) where
  | prepare
  | init (i : Fin n)
  | begin
  | choose (a : Option Alphabet)
  | shift (a : Option Alphabet) (i : Fin n) (q : DState (D i))
  | finish (a : Option Alphabet)
  | output

private abbrev Action (D : Fin n → DFA Alphabet) := Op RingThread Unit (Register D)
private abbrev In (D : Fin n → DFA Alphabet) (A : Type) := Input RingThread Unit (Register D) A
private abbrev Obs (A : Type) := List (Event RingThread Unit A)
private abbrev Store (D : Fin n → DFA Alphabet) (A : Type) := Register D → A

private abbrev silent : Action D := .copy .nul .nul

private def clears (rs : List (Register D)) : List (Action D) :=
  rs.map fun r => .copy r .nul

private def allDFARegs (D : Fin n → DFA Alphabet) : List (Register D) :=
  (List.finRange n).flatMap fun i => (allStates (D i)).map (Register.dfa i)

private theorem mem_regs (i : Fin n) (q : DState (D i)) : Register.dfa i q ∈ allDFARegs D := by
  exact List.mem_flatMap.mpr ⟨i, List.mem_ofFn.mpr ⟨i,rfl⟩, List.mem_map_of_mem (mem_allStates q)⟩

private theorem nul_not_mem_regs : (.nul : Register D) ∉ allDFARegs D := by
  intro h
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  obtain ⟨q, _, eq⟩ := List.mem_map.mp hi
  cases eq

private def shiftRegs (D : Fin n → DFA Alphabet) (i : Fin n) (dst : DState (D i)) : List (Register D) :=
  ((allStates (D i)).filter (fun q => decide (q ≠ dst))).map (Register.dfa i)

private theorem shiftRegs_local (h : r ∈ shiftRegs D i dst) :
    ∃ q, q ≠ dst ∧ r = Register.dfa i q := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact ⟨q, by simpa using (List.mem_filter.mp hq).2, rfl⟩

private theorem mem_shiftRegs {D : Fin n → DFA Alphabet} {i : Fin n} {p dst : DState (D i)} :
    Register.dfa i p ∈ shiftRegs D i dst ↔ p ≠ dst := by
  constructor
  · intro h
    obtain ⟨q,hq,eq⟩ := shiftRegs_local h
    exact (dfa_eq.mp eq).symm ▸ hq
  · intro h
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_allStates p, by simpa⟩)

/-- The nil write is placed first, followed by silent copies into the DFA
registers. The two writes on each DFA thread then install the two tokens. -/
def program (D : Fin n → DFA Alphabet) : Program (Phase Alphabet) (Block D) RingThread (Register D) where
  initial := .boot
  source
    | .prepare => .boot
    | .init i => .init i
    | .begin => .init n
    | .choose _ | .output => .main
    | .shift a i _ => .shift a i
    | .finish a => .shift a n
  target
    | .prepare => .init 0
    | .init i => .init (i.val+1)
    | .begin | .finish _ => .main
    | .choose a => .shift a 0
    | .shift a i _ => .shift a (i.val+1)
    | .output => .done
  ops
    | .prepare => .write none () .nul :: clears (allDFARegs D)
    | .init i => [.write (some i.val) () (.dfa (previous i) (start (D (previous i)))),
        .write (some i.val) () (.dfa i final)]
    | .begin | .choose _ | .finish _ => [silent]
    | .shift a i q =>
      let dst := transition (D i) q a
      .copy (.dfa i dst) (.dfa i q) :: clears (shiftRegs D i dst)
    | .output => (List.finRange n).map fun i => .read (some i.val) () (.dfa i final)

def dfarm (D : Fin n → DFA Alphabet) := (program D).machine

private theorem map_single {f : A → B} {xs : List A} (h : xs.map f = [o]) :
    ∃ x, xs = [x] ∧ f x = o := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    obtain ⟨eq, nil⟩ := List.cons.inj h
    exact ⟨x, by simp [List.map_eq_nil_iff.mp nil], eq⟩

variable {Alphabet A : Type} {n : Nat} {D : Fin n → DFA Alphabet}

private theorem clear_effect (mem : Store D A) (rs : List (Register D)) (xs : List (In D A))
    (ops : xs.map Prod.fst = clears rs) (hn : .nul ∉ rs) :
    events mem xs = [] ∧ ∀ r : Register D, replay mem xs r = if r ∈ rs then mem .nul else mem r := by
  induction rs generalizing mem xs with
  | nil =>
    have : xs = [] := List.map_eq_nil_iff.mp ops
    subst xs
    simp [events, replay]
  | cons dst rs ih =>
    cases xs with
    | nil => simp [clears] at ops
    | cons x xs =>
      obtain ⟨op,v⟩ := x
      simp only [clears, List.map_cons, List.cons.injEq] at ops
      obtain ⟨rfl, tail⟩ := ops
      have dstNe : dst ≠ .nul := fun eq => hn (eq ▸ List.mem_cons_self)
      have next := ih (update mem dst (mem .nul)) xs tail (fun h => hn (List.mem_cons_of_mem _ h))
      refine ⟨next.1, fun r => ?_⟩
      change replay (update mem dst (mem .nul)) xs r = _
      rw [next.2]
      by_cases eq : r = dst <;> by_cases h : r ∈ rs <;>
        simp [update, dstNe.symm, eq, h]

private theorem silent_effect (mem : Store D A) (xs : List (In D A))
    (ops : xs.map Prod.fst = [silent]) : replay mem xs = mem ∧ events mem xs = [] := by
  obtain ⟨⟨op,v⟩, rfl, rfl⟩ := map_single ops
  refine ⟨?_,rfl⟩
  funext r
  by_cases h : r = .nul <;> simp [replay, execute, update, h]

private theorem prep_effect (mem : Store D A) (xs : List (In D A))
    (ops : xs.map Prod.fst = (program D).ops .prepare) :
    ∃ v, replay mem xs = (fun _ => v) ∧ events mem xs = [writeEvent (fun _ => v) 0] := by
  cases xs with
  | nil => simp [program] at ops
  | cons x xs =>
    obtain ⟨op,v⟩ := x
    simp only [program, List.map_cons, List.cons.injEq] at ops
    obtain ⟨rfl, tail⟩ := ops
    have clear := clear_effect (update mem .nul v) _ xs tail nul_not_mem_regs
    refine ⟨v, ?_, by simp [events, execute, clear.1, writeEvent]⟩
    funext r
    change replay (update mem .nul v) xs r = v
    rw [clear.2]
    cases r with
    | nul => simp [nul_not_mem_regs, update]
    | dfa i q => simp [mem_regs, update]

private theorem shift_effect (mem : Store D A) (a : Option Alphabet) (i : Fin n) (q : DState (D i))
    (xs : List (In D A)) (ops : xs.map Prod.fst = (program D).ops (.shift a i q)) :
    let dst := transition (D i) q a
    events mem xs = [] ∧ replay mem xs .nul = mem .nul ∧
      (∀ p, replay mem xs (.dfa i p) = if p = dst then mem (.dfa i q) else mem .nul) ∧
      ∀ j : Fin n, j ≠ i → ∀ p, replay mem xs (.dfa j p) = mem (.dfa j p) := by
  cases xs with
  | nil => simp [program] at ops
  | cons x xs =>
    obtain ⟨op,v⟩ := x
    simp only [program, List.map_cons, List.cons.injEq] at ops
    obtain ⟨rfl, tail⟩ := ops
    let dst := transition (D i) q a
    have nn : Register.nul ∉ shiftRegs D i dst := by
      intro h
      obtain ⟨p,_,eq⟩ := shiftRegs_local h
      cases eq
    let changed := update mem (.dfa i dst) (mem (.dfa i q))
    have tail' : xs.map Prod.fst = clears (shiftRegs D i dst) := tail
    have clear := clear_effect changed _ xs tail' nn
    change events changed xs = [] ∧ replay changed xs .nul = mem .nul ∧
      (∀ p, replay changed xs (.dfa i p) = if p = dst then mem (.dfa i q) else mem .nul) ∧
      (∀ j : Fin n, j ≠ i → ∀ p, replay changed xs (.dfa j p) = mem (.dfa j p))
    refine ⟨clear.1, ?_, ?_, ?_⟩
    · simp [clear.2, nn, changed, update]
    · intro p
      by_cases eq : p = dst <;> simp [clear.2, mem_shiftRegs, changed, update, eq]
    · intro j ne p
      have notMem : Register.dfa j p ∉ shiftRegs D i dst := by
        intro h
        obtain ⟨r,_,eq⟩ := shiftRegs_local h
        cases eq
        exact ne rfl
      have notDst : Register.dfa j p ≠ (.dfa i dst : Register D) := by
        intro eq
        cases eq
        exact ne rfl
      simp [clear.2, notMem, changed, update, notDst]

private def initLabel (k : Nat) : Register D → Nat
  | .nul => 0
  | .dfa i q =>
    if q = start (D i) ∧ next n i < k then first (next n i)
    else if q = final ∧ i.val < k then second i else 0

private theorem initLabel_bound (k : Nat) (r : Register D) : initLabel k r < first k := by
  cases r with
  | nul => simp [initLabel,first]
  | dfa i q =>
    simp only [initLabel]
    split <;> (try split) <;> simp_all [first,second] <;> omega

private theorem initLabel_zero (r : Register D) : initLabel 0 r = 0 := by
  cases r <;> simp [initLabel]

private theorem eq_start_reg (i j : Fin n) (q : DState (D j)) :
    Register.dfa j q = (Register.dfa (previous i) (start (D (previous i))) : Register D) ↔
      indices j = i ∧ q = start (D j) := by
  constructor
  · intro h
    cases h
    exact ⟨next_previous _,rfl⟩
  · rintro ⟨h, rfl⟩
    have eq : previous i = j := by rw [← h, previous_next]
    subst j
    rfl

private theorem eq_final_reg (i j : Fin n) (q : DState (D j)) :
    Register.dfa j q = (Register.dfa i final : Register D) ↔ j = i ∧ q = final := by
  constructor
  · intro h
    cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem initLabel_succ (i : Fin n) (r : Register D) :
    initLabel (i.val+1) r =
      if r = .dfa i final then second i
      else if r = .dfa (previous i) (start (D (previous i))) then first i
      else initLabel i r := by
  cases r with
  | nul => simp [initLabel]
  | dfa j q =>
    have eqNext : indices j = i ↔ next n j = i.val := Fin.ext_iff
    have eqThread : j = i ↔ j.val = i.val := Fin.ext_iff
    simp only [eq_final_reg, eq_start_reg, eqNext, eqThread]
    by_cases isStart : q = start (D j)
    · have nf : q ≠ final := by simp [isStart, start]
      simp [initLabel, isStart]
      split <;> (try split) <;> (try split) <;> simp_all [first] <;> omega
    · by_cases isFinal : q = final
      · simp [initLabel, isFinal]
        split <;> (try split) <;> (try split) <;> simp_all [second] <;> omega
      · simp [initLabel, isStart, isFinal]

private def initInputs (i : Fin n) (u v : A) : List (In D A) :=
  [(.write (some i.val) () (.dfa (previous i) (start (D (previous i)))), u),
   (.write (some i.val) () (.dfa i final), v)]

private theorem init_shape (i : Fin n) (xs : List (In D A))
    (ops : xs.map Prod.fst = (program D).ops (.init i)) : ∃ u v, xs = initInputs i u v := by
  cases xs with
  | nil => simp [program] at ops
  | cons x xs =>
    obtain ⟨op,u⟩ := x
    obtain ⟨hop, tail⟩ := List.cons.inj ops
    obtain ⟨⟨op',v⟩, rfl, hop'⟩ := map_single tail
    change op = _ at hop
    change op' = _ at hop'
    subst op
    subst op'
    exact ⟨u,v,rfl⟩

private theorem writes_agree (f g : Nat → A) (k : Nat)
    (same : ∀ j, j < first k → f j = g j) : writes f k = writes g k := by
  unfold writes
  congr 1
  funext i
  simp [writeEvent, same _ i.isLt]

private theorem init_effect (i : Fin n) (f : Nat → A) (u v : A) :
    let g := update (update f (first i) u) (second i) v
    replay (f ∘ initLabel i) (initInputs (D := D) i u v) = g ∘ initLabel (i.val+1) ∧
    writes f i ++ events (f ∘ initLabel i) (initInputs (D := D) i u v) = writes g (i.val+1) := by
  let g := update (update f (first i) u) (second i) v
  have unchanged (j : Nat) (hj : j < first i) : f j = g j := by
    have h₁ : j ≠ first i := by omega
    have h₂ : j ≠ second i := by simp [first, second] at *; omega
    simp [g, update,h₁,h₂]
  have gv : g (second i) = v := by simp [g,update]
  have gu : g (first i) = u := by simp [g,update,first,second]
  refine ⟨?_, ?_⟩
  · funext r
    simp only [initInputs, replay, List.foldl_cons, execute, List.foldl_nil, Function.comp_apply]
    change update (update (f ∘ initLabel i) _ u) _ v r = g (initLabel (i.val+1) r)
    rw [initLabel_succ]
    by_cases h₁ : r = .dfa i final
    · simp [update, h₁, gv]
    · by_cases h₂ : r = .dfa (previous i) (start (D (previous i)))
      · simp only [update, if_neg h₁, if_pos h₂, gu]
      · simp [update, h₁,h₂,unchanged _ (initLabel_bound i r)]
  · change writes f i ++ events _ _ = writes g (i.val+1)
    rw [writes_next, writes_agree f g i unchanged]
    simp [initInputs, events, writeEvent_first, writeEvent_second, gu, gv]

private def readOps (D : Fin n → DFA Alphabet) (ids : List (Fin n)) : List (Action D) :=
  ids.map fun i => .read (some i.val) () (.dfa i final)

private theorem read_effect (mem : Store D A) (ids : List (Fin n)) (xs : List (In D A))
    (ops : xs.map Prod.fst = readOps D ids) :
    replay mem xs = mem ∧ events mem xs = ids.map (fun i => ⟨.read, some i.val, (), mem (.dfa i final)⟩) := by
  induction ids generalizing xs with
  | nil =>
    have : xs = [] := List.map_eq_nil_iff.mp ops
    subst xs
    exact ⟨rfl,rfl⟩
  | cons i ids ih =>
    cases xs with
    | nil => simp [readOps] at ops
    | cons x xs =>
      obtain ⟨op, v⟩ := x
      obtain ⟨rfl, tail⟩ := List.cons.inj ops
      obtain ⟨ret, log⟩ := ih xs tail
      exact ⟨ret, by simp only [events, execute, List.map_cons, log]⟩

private theorem output_effect (mem : Store D A) (f : Nat → A) (s : Nat → Source)
    (readval : ∀ i : Fin n, mem (.dfa i final) = f (sourceIndex n i (s i)))
    (k : Nat) (hk : k ≤ n) (xs : List (In D A))
    (ops : xs.map Prod.fst = ((program D).ops .output).take k) :
    replay mem xs = mem ∧ events mem xs = outputs f n s k := by
  have h : (program D).ops .output = readOps D (List.finRange n) := rfl
  rw [h, readOps, ← List.map_take] at ops
  obtain ⟨ret, log⟩ := read_effect mem ((List.finRange n).take k) xs ops
  refine ⟨ret, ?_⟩
  rw [log]
  apply List.ext_getElem
  · simp [List.finRange, Nat.min_eq_left hk]
  · intro i hi h'i
    simp [List.finRange, readval, outputs, readEvent, List.getElem_take, List.getElem_ofFn]

/-- Each register holds a value from the nil write or one of its two
initialization writes. A surviving moving token is at the simulated state. -/
private structure Marking (f : Nat → A) (w : Fin n → List (Option Alphabet)) (mem : Store D A) : Prop where
  nul : mem .nul = f 0
  cell : ∀ (i : Fin n) (q : DState (D i)), ∃ s : Source,
    mem (.dfa i q) = f (sourceIndex n i s) ∧ (s = .next → q = run (D i) (w i))

private theorem initial_marking (f : Nat → A) :
    Marking (D := D) f (fun _ => []) (f ∘ initLabel n) := by
  refine ⟨rfl, ?_⟩
  intro i q
  by_cases h : q = start (D i)
  · exact ⟨.next, by simp [initLabel,h,next_lt i.isLt,sourceIndex], fun _ => h⟩
  by_cases last : q = final
  · exact ⟨.own, by simp [initLabel,last,i.isLt,sourceIndex], by simp⟩
  · exact ⟨.nul, by simp [initLabel,h,last,sourceIndex], by simp⟩

private def roundWord (w : List (Option Alphabet)) (a : Option Alphabet) (k : Nat) (i : Fin n) :=
  if i.val < k then w ++ [a] else w

private theorem shift_marking (f : Nat → A) (w : List (Option Alphabet))
    (a : Option Alphabet) (i : Fin n) (q : DState (D i)) (mem : Store D A) (xs : List (In D A))
    (before : Marking f (roundWord w a i) mem) (ops : xs.map Prod.fst = (program D).ops (.shift a i q)) :
    Marking f (roundWord w a (i.val+1)) (replay mem xs) := by
  have effect := shift_effect mem a i q xs ops
  refine ⟨effect.2.1.trans before.nul, ?_⟩
  intro j p
  by_cases jIsI : j = i
  · subst j
    by_cases h : p = transition (D i) q a
    · obtain ⟨s, value, token⟩ := before.cell i q
      refine ⟨s, ?_, fun hs => ?_⟩
      · simpa [h] using (effect.2.2.1 p).trans (if_pos h |>.trans value)
      · have qeq : q = run (D i) w := by simpa [roundWord] using token hs
        simpa only [roundWord, Nat.lt_succ_self, if_pos, run_snoc, qeq] using h
    · exact ⟨.nul, by simpa [h, sourceIndex] using (effect.2.2.1 p).trans (if_neg h |>.trans before.nul), by simp⟩
  · have eq : roundWord w a (i.val+1) j = roundWord w a i j := by
      have ne : j.val ≠ i.val := fun h => jIsI (Fin.ext h)
      have lt : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [roundWord,lt]
    obtain ⟨s, value, token⟩ := before.cell j p
    exact ⟨s, (effect.2.2.2 j jIsI p).trans value, by simpa only [eq] using token⟩

private theorem output_sources (f : Nat → A) (w : List (Option Alphabet)) (mem : Store D A)
    (mark : Marking f (fun _ => w) mem) :
    ∃ s : Nat → Source, (∀ i : Fin n, mem (.dfa i final) = f (sourceIndex n i (s i))) ∧
      ∀ i : Fin n, s i = .next → run (D i) w = final := by
  classical
  let s : Nat → Source := fun j => if h : j < n then Classical.choose (mark.cell ⟨j,h⟩ final) else .nul
  refine ⟨s, fun i => ?_, fun i h => ?_⟩
  · simpa [s, i.isLt] using (Classical.choose_spec (mark.cell i final)).1
  · have eq : s i = Classical.choose (mark.cell i final) := by simp [s,i.isLt]
    exact ((Classical.choose_spec (mark.cell i final)).2 (eq.symm.trans h)).symm

private def Ready (D : Fin n → DFA Alphabet) (q : Phase Alphabet) (mem : Store D A) (es : Obs A) : Prop :=
  match q with
  | .boot => es = []
  | .init k => k ≤ n ∧ ∃ f, mem = f ∘ initLabel k ∧ es = writes f k
  | .main => ∃ f w, Marking f (fun _ => w) mem ∧ es = writes f n
  | .shift a k => ∃ f w, Marking f (roundWord w a k) mem ∧ es = writes f n
  | .done => ∃ f w s, es = ringEvents f n s n ∧ ∀ i : Fin n, s i = .next → run (D i) w = final

private theorem ready_step (b : Block D) (mem : Store D A) (es : Obs A) (xs : List (In D A))
    (ready : Ready D ((program D).source b) mem es) (ops : xs.map Prod.fst = (program D).ops b) :
    Ready D ((program D).target b) (replay mem xs) (es ++ events mem xs) := by
  cases b with
  | prepare =>
    obtain ⟨v, store, log⟩ := prep_effect mem xs ops
    change es = [] at ready
    subst es
    refine ⟨by omega, fun _ => v, ?_, ?_⟩
    · exact store
    · simpa [writes, first, List.ofFn_succ] using log
  | init i =>
    obtain ⟨_,f,rfl,rfl⟩ := ready
    obtain ⟨u,v,rfl⟩ := init_shape i xs ops
    obtain ⟨store,log⟩ := init_effect (D := D) i f u v
    exact ⟨i.isLt, _, store, log⟩
  | begin =>
    obtain ⟨_, f, rfl, rfl⟩ := ready
    obtain ⟨store,log⟩ := silent_effect _ xs ops
    rw [store,log,List.append_nil]
    exact ⟨f,[],initial_marking f,rfl⟩
  | choose a =>
    obtain ⟨f,w,h,rfl⟩ := ready
    obtain ⟨store,log⟩ := silent_effect mem xs ops
    rw [store,log,List.append_nil]
    exact ⟨f,w,by simpa [roundWord] using h,rfl⟩
  | shift a i q =>
    obtain ⟨f,w,h,rfl⟩ := ready
    rw [(shift_effect mem a i q xs ops).1,List.append_nil]
    exact ⟨f,w,shift_marking f w a i q mem xs h ops,rfl⟩
  | finish a =>
    obtain ⟨f,w,h,rfl⟩ := ready
    obtain ⟨store,log⟩ := silent_effect mem xs ops
    rw [store,log,List.append_nil]
    have words : roundWord w a n = (fun _ : Fin n => w ++ [a]) := by
      funext i
      simp [roundWord,i.isLt]
    exact ⟨f,w ++ [a],words ▸ h,rfl⟩
  | output =>
    obtain ⟨f,w,h,rfl⟩ := ready
    obtain ⟨s,values,accepted⟩ := output_sources f w mem h
    have take : ((program D).ops .output).take n = (program D).ops .output := by
      apply List.take_of_length_le
      simp [program,List.finRange]
    have log := (output_effect mem f s values n (Nat.le_refl _) xs (take.symm ▸ ops)).2
    exact ⟨f,w,s,by rw [log]; rfl,accepted⟩

private def WritesOnly (es : Obs A) : Prop := ∀ e ∈ es, e.kind = .write

private theorem writes_only (f : Nat → A) (k : Nat) : WritesOnly (writes f k) := by
  intro e h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  rfl

private theorem writesOnly_safe {es : Obs A} (w : WritesOnly es) :
    ∃ rf, ReadsFrom es rf ∧ (proseGraph es rf).RA := by
  let rf : Rel := fun _ _ => False
  have hr : ReadsFrom es rf := by
    refine ⟨fun _ _ bad => False.elim bad, ?_⟩
    intro j r h kind
    have eq := w r (List.mem_of_getElem? h)
    rw [eq] at kind
    cases kind
  have fwd := traceGraph_forward hr
  refine ⟨rf,hr,fwd.acyclic,fun _ => Forward.acyclic ?_⟩
  rintro a b (edge | co)
  · exact fwd a b edge
  · obtain ⟨_,_,_,_,_,bad⟩ := co
    exact False.elim bad

private theorem ops_without_read (mem : Store D A) (xs : List (In D A))
    (h : ∀ (t : RingThread) (r : Register D), Op.read t () r ∉ xs.map Prod.fst) :
    WritesOnly (events mem xs) := by
  induction xs generalizing mem with
  | nil => simp [events,WritesOnly]
  | cons x xs ih =>
    obtain ⟨op,v⟩ := x
    have old : ∀ (t : RingThread) (r : Register D), Op.read t () r ∉ xs.map Prod.fst := by
      intro t r h'
      exact h t r (List.mem_cons_of_mem _ h')
    cases op with
    | write t x dst =>
      intro e found
      rcases List.mem_cons.mp found with rfl | h'
      · rfl
      · exact ih _ old e h'
    | read t x r => cases x; exact False.elim (h t r List.mem_cons_self)
    | copy dst src => exact ih _ old

private theorem pre_output_writes (b : Block D) (mem : Store D A) (es : Obs A)
    (h : Ready D ((program D).source b) mem es) : WritesOnly es := by
  cases b with
  | prepare =>
    change es = [] at h
    simp [WritesOnly,h]
  | init | begin =>
    obtain ⟨_,f,_,rfl⟩ := h
    exact writes_only f _
  | choose | shift | finish | output =>
    obtain ⟨f,w,_,rfl⟩ := h
    exact writes_only f _

private theorem safe_ring (D : Fin n → DFA Alphabet)
    (noCommon : ¬ ∃ w, ∀ i, run (D i) w = final)
    (v : Nat → A) (w : List (Option Alphabet)) (s : Nat → Source) (k : Nat) (hk : k ≤ n)
    (success : ∀ i : Fin n, i.val < k → s i = .next → run (D i) w = final) :
    ∃ rf, ReadsFrom (ringEvents v n s k) rf ∧ (proseGraph (ringEvents v n s k) rf).RA := by
  classical
  have missing : ∃ i : Fin n, ¬ (i.val < k ∧ s i = .next) := by
    apply Classical.byContradiction
    intro h
    apply noCommon
    refine ⟨w, fun i => ?_⟩
    have both : i.val < k ∧ s i = .next := by
      apply Classical.byContradiction
      intro ne
      exact h ⟨i,ne⟩
    exact success i both.1 both.2
  obtain ⟨i, bad⟩ := missing
  exact ⟨ringRF n k s, ringRF_valid v hk s, ringRA_of_missing hk i.isLt (fun hi hs => bad ⟨hi,hs⟩)⟩

private theorem no_common_safe (D : Fin n → DFA Alphabet)
    (noCommon : ¬ ∃ w, ∀ i, run (D i) w = final) (zero : A) : ModelsProseRA (dfarm D) zero := by
  intro q xs path
  rcases (program D).path_summary (Ready D) ready_step path (fun _ => zero) rfl with
    ⟨phase, ready⟩ | ⟨b, mem, pre, ys, i, ready, ops, log⟩
  · cases phase with
    | boot =>
      change events (fun _ => zero) xs = [] at ready
      rw [ready]
      exact writesOnly_safe (by simp [WritesOnly])
    | init =>
      obtain ⟨_,f,_,log⟩ := ready
      rw [log]
      exact writesOnly_safe (writes_only f _)
    | main | shift =>
      obtain ⟨f,w,_,log⟩ := ready
      rw [log]
      exact writesOnly_safe (writes_only f _)
    | done =>
      obtain ⟨f,w,s,log,accepted⟩ := ready
      rw [log]
      exact safe_ring D noCommon f w s n (Nat.le_refl _) (fun j _ => accepted j)
  · rw [log]
    have written := pre_output_writes b mem pre ready
    cases b with
    | output =>
      obtain ⟨f,w,h,rfl⟩ := ready
      obtain ⟨s,values,accepted⟩ := output_sources f w mem h
      let k := min i n
      have length : ((program D).ops .output).length = n := by simp [program,List.finRange]
      have take : ((program D).ops .output).take k = ((program D).ops .output).take i := by
        dsimp [k]
        by_cases le : i ≤ n
        · simp [Nat.min_eq_left le]
        · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have hk : k ≤ n := Nat.min_le_right _ _
      rw [(output_effect mem f s values k hk ys (take.symm ▸ ops)).2]
      exact safe_ring D noCommon f w s k hk (fun j _ => accepted j)
    | prepare | init | begin | choose | shift | finish =>
      apply writesOnly_safe
      intro e found
      rcases List.mem_append.mp found with hp | hs
      · exact written e hp
      · apply ops_without_read _ _ _ _ hs
        intro t r read
        rw [ops] at read
        have full := List.mem_of_mem_take read
        simp [program, clears, List.mem_map] at full

private def fixedInputs (b : Block D) : List (In D Nat) :=
  ((program D).ops b).map fun op => (op,0)

@[simp] private theorem fixed_ops (b : Block D) :
    (fixedInputs b).map Prod.fst = (program D).ops b := by
  simp [fixedInputs, List.map_map, Function.comp_def]

private theorem replay_zero (ops : List (Action D)) :
    replay (fun _ => 0) (ops.map fun op => (op,0)) = (fun _ => 0) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have step : execute (fun _ => 0) (op,0) = (fun _ => 0) := by
      funext r
      cases op <;> simp [execute,update]
    change replay (execute (fun _ => 0) (op,0)) _ = _
    rw [step,ih]

private def Executed (D : Fin n → DFA Alphabet) (q : Phase Alphabet) (mem : Store D Nat) (es : Obs Nat) : Prop :=
  ∃ xs, Path (dfarm D) (dfarm D).initial xs (.ready q) ∧
    replay (fun _ => 0) xs = mem ∧ events (fun _ => 0) xs = es

private theorem execute_block (b : Block D) (xs : List (In D Nat))
    (ops : xs.map Prod.fst = (program D).ops b) (nonempty : 0 < ((program D).ops b).length)
    (before : Executed D ((program D).source b) mem es) :
    Executed D ((program D).target b) (replay mem xs) (es ++ events mem xs) := by
  obtain ⟨pre,p,store,log⟩ := before
  refine ⟨pre ++ xs, p.append ((program D).block_path b ops nonempty), ?_, ?_⟩
  · rw [replay_append,store]
  · rw [events_append,store,log]

private theorem execute_silent (b : Block D) (ops : (program D).ops b = [silent])
    (before : Executed D ((program D).source b) mem es) :
    Executed D ((program D).target b) mem es := by
  have step := execute_block b (fixedInputs b) (fixed_ops b) (by simp [ops]) before
  obtain ⟨store,log⟩ := silent_effect mem (fixedInputs b) ((fixed_ops b).trans ops)
  rwa [store,log,List.append_nil] at step

private theorem execute_init (k : Nat) (hk : k ≤ n) :
    Executed D (.init k) (id ∘ initLabel k) (writes id k) := by
  induction k with
  | zero =>
    have boot : Executed D .boot (fun _ => 0) [] := ⟨[],.nil _,rfl,rfl⟩
    have next := execute_block (Block.prepare : Block D) (fixedInputs .prepare)
      (fixed_ops _) (by simp [program]) boot
    obtain ⟨v,store,log⟩ := prep_effect (fun _ => 0) (fixedInputs (D := D) .prepare) (fixed_ops _)
    have h := congrFun ((replay_zero ((program D).ops .prepare)).symm.trans store) Register.nul
    change 0 = v at h
    subst v
    have same : (fun _ : Register D => 0) = id ∘ initLabel 0 := by
      funext r
      simp [initLabel_zero]
    rw [store, log, List.nil_append, same] at next
    exact next
  | succ k ih =>
    have before := ih (by omega)
    let i : Fin n := ⟨k,by omega⟩
    let xs := initInputs (D := D) i (first k) (second k)
    have h := execute_block (.init i) xs rfl (by simp [program]) before
    have unit (b : Nat) : update id b b = id := by
      funext z
      by_cases eq : z = b <;> simp [update,eq]
    have unchanged : update (update id (first k) (first k)) (second k) (second k) = id := by
      rw [unit,unit]
    obtain ⟨store,log⟩ := init_effect (D := D) i id (first k) (second k)
    change replay (id ∘ initLabel k) xs = _ at store
    change writes id k ++ events (id ∘ initLabel k) xs = _ at log
    have store' : replay (id ∘ initLabel k) xs = id ∘ initLabel (k+1) := by
      simpa only [i,unchanged] using store
    have log' : writes id k ++ events (id ∘ initLabel k) xs = writes id (k+1) := by
      simpa only [i,unchanged] using log
    rwa [store',log'] at h

private def Tokens (D : Fin n → DFA Alphabet) (w : Fin n → List (Option Alphabet))
    (mem : Store D Nat) : Prop :=
  ∀ i, mem (.dfa i (run (D i) (w i))) = first (next n i)

private theorem execute_round_prefix (w : List (Option Alphabet)) (a : Option Alphabet)
    (before : ∃ mem, Executed D .main mem (writes id n) ∧ Tokens D (fun _ => w) mem)
    (k : Nat) (hk : k ≤ n) : ∃ mem,
    Executed D (.shift a k) mem (writes id n) ∧ Tokens D (roundWord w a k) mem := by
  induction k with
  | zero =>
    obtain ⟨mem, executed, token⟩ := before
    exact ⟨mem, execute_silent (.choose a) rfl executed, by simpa [roundWord] using token⟩
  | succ k ih =>
    obtain ⟨mem, executed, token⟩ := ih (by omega)
    let i : Fin n := ⟨k, by omega⟩
    let q := run (D i) w
    let b : Block D := .shift a i q
    let xs := fixedInputs b
    have effect := shift_effect mem a i q xs (fixed_ops b)
    have step := execute_block b xs (fixed_ops b) (by simp [b,program]) executed
    rw [effect.1,List.append_nil] at step
    refine ⟨replay mem xs,step,?_⟩
    intro j
    by_cases h : j = i
    · subst j
      have value : mem (.dfa i q) = first (next n i) := by simpa [q,roundWord,i] using token i
      have st : run (D i) (roundWord w a (k+1) i) = transition (D i) q a := by
        simp [roundWord,i,run_snoc,q]
      rw [st, effect.2.2.1, if_pos rfl, value]
    · have eq : roundWord w a (k+1) j = roundWord w a k j := by
        have ne : j.val ≠ k := fun eq => h (Fin.ext eq)
        have lt : j.val < k+1 ↔ j.val < k := by omega
        simp [roundWord,lt]
      rw [eq, effect.2.2.2 j h]
      exact token j

private theorem execute_round (w : List (Option Alphabet)) (a : Option Alphabet)
    (before : ∃ mem, Executed D .main mem (writes id n) ∧ Tokens D (fun _ => w) mem) :
    ∃ mem, Executed D .main mem (writes id n) ∧ Tokens D (fun _ => w ++ [a]) mem := by
  obtain ⟨mem, executed, token⟩ := execute_round_prefix w a before n (Nat.le_refl _)
  refine ⟨mem, execute_silent (.finish a) rfl executed, ?_⟩
  intro i
  simpa [roundWord,i.isLt] using token i

private theorem execute_word (D : Fin n → DFA Alphabet) (w : List (Option Alphabet)) :
    ∃ mem, Executed D .main mem (writes id n) ∧ Tokens D (fun _ => w) mem := by
  have empty : ∃ mem, Executed D .main mem (writes id n) ∧ Tokens D (fun _ => []) mem := by
    refine ⟨_, execute_silent Block.begin rfl (execute_init n (Nat.le_refl _)), ?_⟩
    intro i
    have hn := next_lt i.isLt
    simp [initLabel,run,hn]
  have follow (rest pre : List (Option Alphabet))
      (seen : ∃ mem, Executed D .main mem (writes id n) ∧ Tokens D (fun _ => pre) mem) :
      ∃ mem, Executed D .main mem (writes id n) ∧ Tokens D (fun _ => pre ++ rest) mem := by
    induction rest generalizing pre with
    | nil => simpa using seen
    | cons a rest ih =>
      simpa [List.append_assoc] using ih (pre ++ [a]) (execute_round pre a seen)
  simpa using follow w [] empty

private theorem common_unsafe (D : Fin n → DFA Alphabet) (hn : 0 < n)
    (common : ∃ w, ∀ i, run (D i) w = final) : ¬ ModelsProseRA (dfarm D) (0 : Nat) := by
  rintro model
  obtain ⟨w,accepted⟩ := common
  obtain ⟨mem,executed,token⟩ := execute_word D w
  let s : Nat → Source := fun _ => .next
  have value (i : Fin n) : mem (.dfa i final) = id (sourceIndex n i (s i)) := by
    simpa [accepted i,s,sourceIndex] using token i
  have len : ((program D).ops .output).length = n := by simp [program,List.finRange]
  have ops : (fixedInputs (D := D) .output).map Prod.fst = ((program D).ops .output).take n := by
    rw [fixed_ops, List.take_of_length_le (by omega)]
  have step := execute_block (Block.output : Block D) _ (fixed_ops _) (by simpa [len] using hn) executed
  rw [(output_effect mem id s value n (Nat.le_refl _) _ ops).2] at step
  obtain ⟨_,path,_,log⟩ := step
  obtain ⟨rf,valid,safe⟩ := model path
  change events (fun _ => 0) _ = ringEvents id n s n at log
  rw [log] at valid safe
  rw [ringRF_unique id (fun _ _ eq => eq) valid] at safe
  exact ring_not_RA hn (fun _ _ => rfl) safe

/-- The repaired reduction for single-variable RA under the primed rule.
The DFA family is nonempty so its threads form a ring. The input alphabet
can be any finite alphabet, represented, for example, by `Fin m`. -/
theorem dfarm_violates_RA_iff (D : Fin n → DFA Alphabet) (hn : 0 < n) :
    (¬ ModelsProseRA (dfarm D) (0 : Nat)) ↔ ∃ w, ∀ i, (D i).Accepts w := by
  rw [← normalized_intersection D hn]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro noCommon
    exact bad (no_common_safe D noCommon 0)
  · exact common_unsafe D hn

/-- With an empty intersection every initialized run satisfies RA over
any choice of payload domain and its initial value. -/
theorem dfarm_models_RA_of_empty (D : Fin n → DFA Alphabet) (hn : 0 < n)
    (empty : ¬ ∃ w, ∀ i, (D i).Accepts w) (zero : A) : ModelsProseRA (dfarm D) zero :=
  no_common_safe D (fun common => empty ((normalized_intersection D hn).mp common)) zero

/-- RA consistency is the emptiness side of the reduction. -/
theorem dfarm_models_RA_iff (D : Fin n → DFA Alphabet) (hn : 0 < n) :
    ModelsProseRA (dfarm D) (0 : Nat) ↔ ¬ ∃ w, ∀ i, (D i).Accepts w :=
  ⟨fun safe common => (dfarm_violates_RA_iff D hn).mpr common safe,
   fun empty => dfarm_models_RA_of_empty D hn empty 0⟩

private def allBlocks (D : Fin n → DFA Alphabet) (alphabet : List Alphabet) : List (Block D) :=
  [.prepare,.begin,.output] ++ (List.finRange n).map Block.init ++
    (none :: alphabet.map some).flatMap (fun a => [.choose a,.finish a] ++
      (List.finRange n).flatMap (fun i => (allStates (D i)).map (Block.shift a i)))

private theorem allBlocks_complete (alphabet : List Alphabet) (all : ∀ a, a ∈ alphabet)
    (b : Block D) : b ∈ allBlocks D alphabet := by
  have memFin (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
  have memLetter (a : Option Alphabet) : a ∈ none :: alphabet.map some := by
    cases a with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (all a))
  cases b with
  | prepare | begin | output => simp [allBlocks]
  | init i =>
    simp only [allBlocks, List.mem_append]
    exact .inl (.inr (List.mem_map_of_mem (memFin i)))
  | choose a =>
    simp only [allBlocks, List.mem_append]
    exact .inr (List.mem_flatMap.mpr ⟨a,memLetter a,List.mem_append_left _ List.mem_cons_self⟩)
  | finish a =>
    simp only [allBlocks, List.mem_append]
    exact .inr (List.mem_flatMap.mpr
      ⟨a,memLetter a,List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  | shift a i q =>
    simp only [allBlocks, List.mem_append]
    exact .inr (List.mem_flatMap.mpr ⟨a,memLetter a,List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i,memFin i,List.mem_map_of_mem (mem_allStates q)⟩)⟩)

private theorem block_entry (b : Block D) :
    ∃ xs : List (In D Unit), Path (dfarm D) (dfarm D).initial xs (.ready ((program D).source b)) := by
  suffices reachable : ∃ mem es, Executed D ((program D).source b) mem es by
    obtain ⟨_,_,_,p,_,_⟩ := reachable
    exact ⟨_, p.mapValues (fun _ => ())⟩
  cases b with
  | prepare => exact ⟨fun _ => 0, [], [], .nil _,rfl,rfl⟩
  | init i => exact ⟨_,_,execute_init i (Nat.le_of_lt i.isLt)⟩
  | begin => exact ⟨_,_,execute_init n (Nat.le_refl _)⟩
  | choose | output =>
    obtain ⟨_,executed,_⟩ := execute_word D []
    exact ⟨_,_,executed⟩
  | shift a i q =>
    obtain ⟨_,executed,_⟩ := execute_round_prefix [] a (execute_word D []) i (Nat.le_of_lt i.isLt)
    exact ⟨_,_,executed⟩
  | finish a =>
    obtain ⟨_,executed,_⟩ := execute_round_prefix [] a (execute_word D []) n (Nat.le_refl _)
    exact ⟨_,_,executed⟩

/-- An enumerated finite input alphabet produces a well-formed register machine
in the shared semantics, including reachability of every edge source. -/
theorem dfarm_wellFormed (D : Fin n → DFA Alphabet) (alphabet : List Alphabet) (all : ∀ a, a ∈ alphabet) :
    (dfarm D).WellFormed := by
  apply (program D).machine_wellFormed (allBlocks D alphabet) (allBlocks_complete alphabet all)
    (.nul :: allDFARegs D) _ block_entry
  intro r
  cases r with
  | nul => exact List.mem_cons_self
  | dfa i q => exact List.mem_cons_of_mem _ (mem_regs i q)

end RA.PSPACE.Repaired
