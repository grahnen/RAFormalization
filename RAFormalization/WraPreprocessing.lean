import RAFormalization.WraSaturation

/-! From the two backward preprocessing checks to the verdict on one
unbounded data domain. The graph proof itself is independent of these checks. -/

namespace RA

variable {Q T X R A B : Type} [DecidableEq R]

/-- The fresh values needed by Lemma 2.3 exist outside any finite list. -/
def Unbounded (A : Type) : Prop := ∀ xs : List A, ∃ a, a ∉ xs

private theorem encode_values (fresh : Unbounded A) (zero : A) (z : B) (values : List B) :
    ∃ (enc : B → A) (dec : A → B), enc z = zero ∧ dec zero = z ∧
      ∀ b ∈ values, dec (enc b) = b := by
  classical
  induction values with
  | nil => exact ⟨fun _ ↦ zero, fun _ ↦ z, rfl, rfl, by simp⟩
  | cons b values ih =>
    obtain ⟨enc, dec, init, back, inv⟩ := ih
    by_cases old : b = z ∨ b ∈ values
    · refine ⟨enc, dec, init, back, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | later
      · rcases old with rfl | mem
        · rw [init, back]
        · exact inv _ mem
      · exact inv _ later
    obtain ⟨a, unused⟩ := fresh (zero :: values.map enc)
    have nz : z ≠ b := fun eq ↦ old (.inl eq.symm)
    have na : zero ≠ a := fun eq ↦ unused (eq ▸ List.mem_cons_self)
    refine ⟨fun c ↦ if c = b then a else enc c, fun v ↦ if v = a then b else dec v,
      by simp [nz, init], by simp [na, back], ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | later
    · simp
    · have ne : c ≠ b := fun eq ↦ old (.inr (eq ▸ later))
      have seen : enc c ≠ a := fun eq ↦ unused
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, later, eq⟩))
      simp [ne, seen, inv c later]

theorem TraceWRA.map {es : List (Event T X A)} (safe : TraceWRA es) (f : A → B) :
    TraceWRA (es.map (Event.map f)) := by
  obtain ⟨rf, valid, good⟩ := safe
  exact ⟨rf, valid.map f, by rw [traceGraph_map, writeOn_map]; exact good⟩

/-- Encode only the finitely many payloads in a given run and decode its
consistent graph. The initial value is preserved in both directions. -/
theorem Machine.modelsWRA_iff_all (M : Machine Q T X R) (zero : A) (fresh : Unbounded A) :
    M.ModelsWRA zero ↔ ∀ (B : Type) (z : B), M.ModelsWRA z := by
  refine ⟨?_, fun all ↦ all A zero⟩
  intro safe B z q xs path
  obtain ⟨enc, dec, _, back, inv⟩ := encode_values fresh zero z (xs.map Prod.snd)
  have h := (safe (path.mapValues enc)).map dec
  have restore : (xs.map fun s ↦ (s.1, enc s.2)).map (fun s ↦ (s.1, dec s.2)) = xs := by
    rw [List.map_map]
    apply Eq.trans _ (List.map_id xs)
    apply List.map_congr_left
    intro s member
    simp [inv s.2 (List.mem_map_of_mem member)]
  rw [← events_map, restore, back] at h
  exact h

namespace Algorithm2

/-- A read can select any earlier matching write. -/
private def Supported (es : List (Event T X A)) : Prop :=
  ∀ (j : Nat) r, es[j]? = some r → r.kind = .read →
    ∃ i, i < j ∧ ∃ w ∈ es[i]?, w.kind = .write ∧ w.var = r.var ∧ w.value = r.value

private theorem Supported.snoc {es : List (Event T X A)} (good : Supported es)
    (e : Event T X A)
    (source : e.kind = .read → ∃ w ∈ es, w.kind = .write ∧ w.var = e.var ∧ w.value = e.value) :
    Supported (es ++ [e]) := by
  intro j r atRead kind
  by_cases lt : j < es.length
  · rw [List.getElem?_append_left lt] at atRead
    obtain ⟨i, earlier, h⟩ := good j r atRead kind
    exact ⟨i, earlier, by rw [List.getElem?_append_left (Nat.lt_trans earlier lt)]; exact h⟩
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atRead
  simp at bound
  have eq : j = es.length := by omega
  subst j
  rw [List.getElem?_concat_length] at atRead
  cases atRead
  obtain ⟨w, mem, rest⟩ := source kind
  obtain ⟨i, atWrite⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp atWrite
  exact ⟨i, hi, w, by rw [List.getElem?_append_left hi]; exact atWrite, rest⟩

private theorem Supported.graph {es : List (Event T X A)} (good : Supported es) :
    ∃ rf, ReadsFrom es rf := by
  let source (i j : Nat) := i < j ∧ ∃ w ∈ es[i]?, ∃ r ∈ es[j]?,
    w.kind = .write ∧ r.kind = .read ∧ w.var = r.var ∧ w.value = r.value
  let rf : Rel := fun i j ↦ ∃ h : ∃ k, source k j, i = Classical.choose h
  refine ⟨rf, ?_, ?_⟩
  · rintro i j ⟨h, rfl⟩
    exact Classical.choose_spec h
  · intro j r found kind
    obtain ⟨i, before, w, hw, wk, var, value⟩ := good j r found kind
    have h : ∃ k, source k j := ⟨i, before, w, hw, r, found, wk, kind, var, value⟩
    refine ⟨Classical.choose h, ⟨h, rfl⟩, ?_⟩
    rintro k ⟨_, eq⟩
    exact eq

/-- Registers live for x at this cut already hold a value written on x. -/
private def Supplied (M : Machine Q T X R) (q : Q) (mem : R → A) (es : List (Event T X A)) :=
  ∀ a x, Live M q a x → ∃ w ∈ es, w.kind = .write ∧ w.var = x ∧ w.value = mem a

private theorem supported_path {M : Machine Q T X R} (ok : Preprocessed M)
    {q s : Q} {xs : List (Input T X R A)} (path : Path M q xs s)
    (reach : Reachable M q) (mem : R → A) (es : List (Event T X A))
    (good : Supported es) (given : Supplied M q mem es) :
    Supported (es ++ events mem xs) := by
  induction path generalizing mem es with
  | nil => simpa [events] using good
  | @cons q s u op v tail edge _ ih =>
    have next := reach.step edge
    cases op with
    | read t x a =>
      let e : Event T X A := ⟨.read, t, x, mem a⟩
      have good' := good.snoc e (fun _ ↦ given a x (.read edge))
      rw [show events mem ((.read t x a, v) :: tail) = [e] ++ events mem tail from rfl,
          ← List.append_assoc]
      apply ih next mem _ good'
      intro b y live
      obtain ⟨w, hw, rest⟩ := given b y (.back edge rfl live)
      exact ⟨w, List.mem_append_left _ hw, rest⟩
    | copy dst src =>
      apply ih next (update mem dst (mem src)) es good
      intro b y live
      have pred := given (copyRegister dst src b) y (.back edge rfl live)
      by_cases eq : b = dst <;> simpa [copyRegister, update, eq] using pred
    | write t x a =>
      let e : Event T X A := ⟨.write, t, x, v⟩
      have good' := good.snoc e (by intro h; cases h)
      rw [show events mem ((.write t x a, v) :: tail) =
            [e] ++ events (update mem a v) tail from rfl, ← List.append_assoc]
      apply ih next (update mem a v) _ good'
      intro b y live
      by_cases eq : b = a
      · subst b
        obtain ⟨pre, before⟩ := reach
        have same : x = y := Classical.byContradiction fun ne ↦
          ok.2 ⟨pre, q, s, t, x, a, y, before, edge, ne, live⟩
        exact ⟨e, by simp, rfl, same, by simp [update, e]⟩
      · obtain ⟨w, hw, wk, var, val⟩ := given b y (.back edge (by simp [predecessor, eq]) live)
        exact ⟨w, List.mem_append_left _ hw, wk, var, by simp [update, eq, val]⟩

theorem Preprocessed.validGraphs {M : Machine Q T X R} (ok : Preprocessed M) :
    ValidGraphs M := by
  intro A zero q xs path
  have h := supported_path ok (path.tag 1) ⟨[], .nil _⟩ (fun _ ↦ (0, zero)) []
    (by simp [Supported]) (fun a x live ↦ False.elim (ok.1 ⟨a, x, live⟩))
  exact Supported.graph (by simpa [taggedEvents] using h)

/-- Proposition 3.9 for a fixed unbounded data domain, with the actual
preprocessing verdict and no assumed existence of reads-from graphs. -/
theorem correct_on {M : Machine Q T X R} (zero : A) (fresh : Unbounded A) :
    Correct M zero := by
  intro _ ok
  exact (M.modelsWRA_iff_all zero fresh).trans (modelsWRA_iff_no_unsafe M ok.validGraphs)

theorem modelsWRA_iff_no_report_on {M : Machine Q T X R} (zero : A)
    (fresh : Unbounded A) (ok : Preprocessed M) :
    M.ModelsWRA zero ↔ ¬ ∃ n, ReportsIn M n :=
  (M.modelsWRA_iff_all zero fresh).trans (modelsWRA_iff_no_report M ok.validGraphs)

/-- A ghost would read tag zero, but every matching write has a positive tag. -/
theorem ValidGraphs.noGhost {M : Machine Q T X R} (good : ValidGraphs M) :
    ¬ GhostUnsafe M := by
  intro bad
  obtain ⟨xs, q, s, t, x, a, path, read, unwritten⟩ := (ghost_unsafe_iff M).mp bad
  obtain ⟨b, originEq⟩ := Option.isSome_iff_exists.mp unwritten
  let mem : R → Nat × Unit := fun _ ↦ (0, ())
  let ops := xs ++ [(.read t x a, ())]
  let es := events mem (tag 1 xs)
  let r : Event T X (Nat × Unit) := ⟨.read, t, x, (0, ())⟩
  have erase : (tag 1 xs).map Prod.fst = xs.map Prod.fst := by
    have h := congrArg (List.map Prod.fst) (tag_forget 1 xs)
    simpa [List.map_map, Function.comp_def] using h
  have init : replay mem (tag 1 xs) a = (0, ()) :=
    replay_origin_some mem ((origin_eq_of_operations erase a).trans originEq)
  have eq : taggedEvents () ops = es ++ [r] := by
    change events mem (tag 1 (xs ++ _)) = _
    rw [tag_append, events_append]
    simp only [tag, events, init]
    rfl
  have atRead : (taggedEvents () ops)[es.length]? = some r := by
    rw [eq, List.getElem?_concat_length]
  obtain ⟨rf, valid⟩ := good Unit () (xs := ops) (path.append (.cons read (.nil _)))
  obtain ⟨i, src, _⟩ := valid.2 _ _ atRead rfl
  obtain ⟨_, w, hw, e, he, kind, _, _, value⟩ := valid.1 _ _ src
  have same := Option.some.inj ((Option.mem_def.mp he).symm.trans atRead)
  subst e
  have lower : 1 ≤ w.value.1 := tagged_write_lower mem ops (List.mem_of_getElem? hw) kind
  rw [value] at lower
  exact Nat.not_lt_zero 0 lower

theorem validGraphs_iff_preprocessed {M : Machine Q T X R} :
    ValidGraphs M ↔ Preprocessed M :=
  ⟨fun h ↦ ⟨h.noGhost, h.noMismatch⟩, Preprocessed.validGraphs⟩

/-- End-to-end correctness with both preprocessing checks and all saturation
rounds. No assumption on graph validity or on prior passes is needed. -/
theorem modelsWRA_iff_pipeline (M : Machine Q T X R) (zero : A) (fresh : Unbounded A) :
    M.ModelsWRA zero ↔ Preprocessed M ∧ ¬ ∃ n, ReportsIn M n := by
  constructor
  · intro safe
    have all := (M.modelsWRA_iff_all zero fresh).mp safe
    have valid : ValidGraphs M := by
      intro B z q xs path
      obtain ⟨rf, graph, _⟩ := M.modelsAllWRA_iff_tagged.mp all B z path
      exact ⟨rf, graph⟩
    exact ⟨validGraphs_iff_preprocessed.mp valid, (modelsWRA_iff_no_report M valid).mp all⟩
  · rintro ⟨ok, noReport⟩
    exact (modelsWRA_iff_no_report_on zero fresh ok).mpr noReport

/-- Regression for the spurious Rule 6(b) path in the printed system. -/
theorem rejects_rule6_false_positive : ¬ Unsafe Figure11.machine :=
  sound _ (fun _ zero _ _ path ↦ Figure11.machine_wra zero path)

/-- The two tests exactly as printed, including unrestricted copy
transparency. They can reject additional safe machines. -/
def PrintedPreprocessed (M : Machine Q T X R) : Prop :=
  (¬ ∃ a x, PrintedLive M M.initial a x) ∧
  ¬ ∃ q s t y a x, M.edge q (.write t y a) s ∧ y ≠ x ∧ PrintedLive M s a x

/-- The captions exclude self-copies. On machines without those silent
steps, every genuine live register is marked by the printed rules. -/
theorem printed_of_live {M : Machine Q T X R}
    (distinct : ∀ q s a, ¬ M.edge q (.copy a a) s) {q a x}
    (live : Live M q a x) : PrintedLive M q a x := by
  induction live with
  | read edge => exact .read edge
  | @back q s op a b x edge pred _ ih =>
    cases op with
    | read =>
      cases Option.some.inj pred
      exact .readTransparent edge ih
    | write t y dst =>
      by_cases eq : a = dst
      · simp [predecessor, eq] at pred
      have same : a = b := by simpa [predecessor, eq] using pred
      subst b
      exact .writeTransparent edge (Ne.symm eq) ih
    | copy dst src =>
      have ne : dst ≠ src := by
        rintro rfl
        exact distinct _ _ _ edge
      by_cases eq : a = dst
      · subst a
        have same : src = b := by simpa [predecessor] using pred
        subst b
        exact .copyTarget edge ne ih
      · have same : a = b := by simpa [predecessor, eq] using pred
        subst b
        exact .copy edge ne ih

/-- Proposition 3.9 also holds after passing the literal Figures 9–10
on machines without identity copies. This does not assert that those
preprocessing rules are themselves sound. -/
theorem correct_after_printed {M : Machine Q T X R} (zero : A) (fresh : Unbounded A)
    (distinct : ∀ q s a, ¬ M.edge q (.copy a a) s) (ok : PrintedPreprocessed M) :
    M.ModelsWRA zero ↔ ¬ ∃ n, ReportsIn M n := by
  apply modelsWRA_iff_no_report_on zero fresh
  constructor
  · rintro ⟨a, x, live⟩
    exact ok.1 ⟨a, x, printed_of_live distinct live⟩
  · rintro ⟨_, q, s, t, y, a, x, _, edge, ne, live⟩
    exact ok.2 ⟨q, s, t, y, a, x, edge, ne, printed_of_live distinct live⟩

end Algorithm2
end RA
