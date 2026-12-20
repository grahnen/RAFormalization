import RAFormalization.WraConditions

/-! Section 3.3. Cut the machine run immediately after its first violating read. -/

namespace RA

variable {Q T X R A : Type} [DecidableEq R]

private theorem read_cut (mem : R → A) (xs : List (Input T X R A))
    {r : Nat} {e : Event T X A} (atRead : (events mem xs)[r]? = some e)
    (kind : e.kind = .read) :
    ∃ pre post a v, xs = pre ++ (.read e.thread e.var a, v) :: post ∧
      events mem (pre ++ [(.read e.thread e.var a, v)]) = (events mem xs).take (r + 1) := by
  induction xs generalizing mem r with
  | nil => simp [events] at atRead
  | cons step tail ih =>
    rcases step with ⟨op, value⟩
    cases op with
    | copy dst src =>
      obtain ⟨pre, post, a, v, eq, trace⟩ := ih (execute mem (.copy dst src, value)) atRead
      exact ⟨(.copy dst src, value) :: pre, post, a, v, congrArg _ eq, trace⟩
    | write t x dst =>
      cases r with
      | zero => simp [events] at atRead; subst e; cases kind
      | succ r =>
        obtain ⟨pre, post, a, v, eq, trace⟩ :=
          ih (execute mem (.write t x dst, value)) (r := r) atRead
        exact ⟨(.write t x dst, value) :: pre, post, a, v, congrArg _ eq,
          congrArg (List.cons _) trace⟩
    | read t x src =>
      cases r with
      | zero =>
        simp [events] at atRead
        subst e
        exact ⟨[], tail, src, value, rfl, rfl⟩
      | succ r =>
        obtain ⟨pre, post, a, v, eq, trace⟩ := ih mem (r := r) atRead
        exact ⟨(.read t x src, value) :: pre, post, a, v, congrArg _ eq,
          congrArg (List.cons _) trace⟩

private theorem lookup_take {es : List A} {i n : Nat} {e : A} :
    (es.take n)[i]? = some e ↔ i < n ∧ es[i]? = some e := by
  rw [List.getElem?_take]
  split <;> simp_all <;> omega

theorem ReadsFrom.take {es : List (Event T X A)} {rf : Rel} (valid : ReadsFrom es rf) (n : Nat) :
    ReadsFrom (es.take n) (restrict n rf) := by
  constructor
  · rintro i j ⟨edge, hi, hj⟩
    obtain ⟨order, w, hw, r, hr, rest⟩ := valid.1 _ _ edge
    exact ⟨order, w, lookup_take.mpr ⟨hi, hw⟩, r, lookup_take.mpr ⟨hj, hr⟩, rest⟩
  · intro j r found read
    obtain ⟨hj, hr⟩ := lookup_take.mp found
    obtain ⟨i, edge, unique⟩ := valid.2 j r hr read
    exact ⟨i, ⟨edge, Nat.lt_trans (valid.1 i j edge).1 hj, hj⟩, fun k h ↦ unique k h.1⟩

private theorem take_hb {es : List (Event T X A)} {rf : Rel} (valid : ReadsFrom es rf)
    {i j n : Nat} (path : (traceGraph es rf).hb i j) (bound : j < n) :
    (traceGraph (es.take n) (restrict n rf)).hb i j := by
  apply (path.restrict_target (traceGraph_forward valid) bound).mono
  rintro a b ⟨po | read, ha, hb⟩
  · obtain ⟨order, e, he, f, hf, eq⟩ := po
    exact .inl ⟨order, e, lookup_take.mpr ⟨ha, he⟩, f, lookup_take.mpr ⟨hb, hf⟩, eq⟩
  · exact .inr ⟨read, ha, hb⟩

/-- Lemma 3.5. The cut includes the read transition itself. Earlier prefixes
are measured by their numbers of observable events, so silent copies count zero. -/
theorem Path.first_violation {M : Machine Q T X R} {q xs} (zero : A)
    (path : Path M M.initial xs q) {rf : Rel}
    (valid : ReadsFrom (events (fun _ ↦ zero) xs) rf)
    (bad : ¬ (traceGraph (events (fun _ ↦ zero) xs) rf).WRA (writeOn (events (fun _ ↦ zero) xs))) :
    let es := events (fun _ ↦ zero) xs
    ∃ pre post t x a v u r,
      xs = pre ++ (.read t x a, v) :: post ∧
      Path M M.initial (pre ++ [(.read t x a, v)]) u ∧
      events (fun _ ↦ zero) (pre ++ [(.read t x a, v)]) = es.take (r + 1) ∧
      (es.take (r + 1)).length = r + 1 ∧
      ReadsFrom (es.take (r + 1)) (restrict (r + 1) rf) ∧
      (∃ w m,
        let cut := es.take (r + 1)
        let graph := traceGraph cut (restrict (r + 1) rf)
        writeOn cut x w ∧ writeOn cut x m ∧ graph.hb w m ∧ graph.hb m r ∧
          restrict (r + 1) rf w r) ∧
      ∀ k, k ≤ r → ¬ (traceGraph es rf).BadPrefix (writeOn es) k := by
  obtain ⟨x, w, m, r, wm, mr, bound, hw, hm, first, last, source, earliest⟩ :=
    firstWraViolation valid bad
  obtain ⟨_, src, atSrc, e, he, _, read, same, _⟩ := valid.1 _ _ source
  obtain ⟨pre, post, a, v, eq, trace⟩ := read_cut _ xs he read
  have split := path
  rw [eq, ← List.singleton_append, ← List.append_assoc] at split
  obtain ⟨u, before, _⟩ := split.split
  refine ⟨pre, post, e.thread, e.var, a, v, u, r, eq, before, trace,
    by rw [List.length_take, Nat.min_eq_left bound], valid.take _, ?_, earliest⟩
  obtain ⟨w₁, atW, rest⟩ := hw
  obtain ⟨w₂, atM, rest'⟩ := hm
  have eq := Option.some.inj ((Option.mem_def.mp atSrc).symm.trans (Option.mem_def.mp atW))
  subst src
  have variableEq : e.var = x := same.symm.trans rest.2
  rw [variableEq]
  exact ⟨w, m, ⟨w₁, lookup_take.mpr ⟨by omega, atW⟩, rest⟩,
    ⟨w₂, lookup_take.mpr ⟨by omega, atM⟩, rest'⟩, take_hb valid first (by omega),
    take_hb valid last (by omega), source, by omega, by omega⟩

/-- Proposition 3.6 under the read-source premise of Section 3.3. -/
theorem Machine.violating_run {M : Machine Q T X R} (zero : A) (fresh : Unbounded A)
    (sources : PriorWrite M zero) (bad : ¬ M.ModelsWRA zero) :
    ∃ (xs : List (Input T X R A)), ∃ t x a v q rf,
      let run := xs ++ [(.read t x a, v)]
      let es := events (fun _ ↦ zero) run
      Path M M.initial run q ∧ Differentiated es ∧ ReadsFrom es rf ∧
      ∃ w m r, r + 1 = es.length ∧ writeOn es x w ∧ writeOn es x m ∧
        (traceGraph es rf).hb w m ∧ (traceGraph es rf).hb m r ∧ rf w r := by
  classical
  apply Classical.byContradiction
  intro absent
  apply bad
  apply (M.modelsWRA_iff_differentiated zero fresh).mpr
  intro q xs path diff
  obtain ⟨rf, valid⟩ := sources.graph path
  refine ⟨rf, valid, ?_⟩
  apply Classical.byContradiction
  intro violation
  obtain ⟨pre, post, t, x, a, v, u, r, _, before, trace, len, graph, witness, _⟩ :=
    path.first_violation zero valid violation
  apply absent
  refine ⟨pre, t, x, a, v, u, restrict (r + 1) rf, before, ?_, ?_, ?_⟩
  · rw [trace]
    intro i j e f hi hj
    exact diff i j e f (lookup_take.mp hi).2 (lookup_take.mp hj).2
  · rwa [trace]
  · obtain ⟨w, m, rest⟩ := witness
    rw [trace]
    exact ⟨w, m, r, len.symm, rest⟩

end RA
