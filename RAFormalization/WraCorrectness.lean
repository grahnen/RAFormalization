import RAFormalization.WraPrefixes
import RAFormalization.WraPreprocessingRules
import RAFormalization.WraSaturation

/-! Section 3.5. Saturation and the correctness of Algorithm 2. -/

namespace RA.Algorithm2

variable {Q T X R A : Type} [DecidableEq R]

private def labels : Op T X R → List (T × X)
  | .write t x _ | .read t x _ => [(t, x)]
  | .copy .. => []

/-- Only source states and labels of actual transitions can occur in a fact. -/
private theorem fact_support {M : Machine Q T X R} (states : List Q) (ts : List T) (vs : List X)
    (support : ∀ q op s, M.edge q op s → q ∈ states ∧
      ∀ t x, (t, x) ∈ labels op → t ∈ ts ∧ x ∈ vs)
    {q status a c x} (fact : Fact M q status a c x) :
    q ∈ states ∧ x ∈ vs ∧ ∀ t, c = .thread t → t ∈ ts := by
  induction fact with
  | seed read =>
    obtain ⟨state, obs⟩ := support _ _ _ read
    obtain ⟨thread, var⟩ := obs _ _ List.mem_cons_self
    exact ⟨state, var, by rintro _ ⟨⟩; exact thread⟩
  | step edge rule _ ih =>
    obtain ⟨state, obs⟩ := support _ _ _ edge
    refine ⟨state, ih.2.1, ?_⟩
    cases rule with
    | differentRead | pending | sameSource | copyRegister => intro t eq; cases eq
    | differentWrite | intermediate =>
      rintro _ ⟨⟩
      exact (obs _ _ List.mem_cons_self).1
    | writeTransparent | readTransparent | copyThread => exact ih.2.2

/-- Enumerate the four coordinates counted in Section 3.6 and the two statuses. -/
private theorem keys_of_machine (M : Machine Q T X R) (wf : M.WellFormed) :
    ∃ keys : List (Key Q T X R), ∀ key, key.Holds M → key ∈ keys := by
  obtain ⟨⟨regs, allRegs⟩, ⟨edges, edgeIff⟩, _⟩ := wf
  let states := edges.map Prod.fst
  let obs := edges.flatMap fun e ↦ labels e.2.1
  let ts := obs.map Prod.fst
  let vs := obs.map Prod.snd
  let cursors : List (Cursor T R) := ts.map Cursor.thread ++ regs.map Cursor.register
  let statuses := [Status.visible, Status.hidden]
  refine ⟨states.flatMap (fun q ↦ vs.flatMap fun x ↦ regs.flatMap fun a ↦
    cursors.flatMap fun c ↦ statuses.map fun s ↦ (⟨q, x, ⟨s, a, c⟩⟩ : Key Q T X R)), ?_⟩
  rintro ⟨q, x, ⟨s, a, c⟩⟩ fact
  have support : ∀ q op u, M.edge q op u → q ∈ states ∧
      ∀ t x, (t, x) ∈ labels op → t ∈ ts ∧ x ∈ vs := by
    intro q op u step
    have mem := (edgeIff q op u).mp step
    refine ⟨List.mem_map_of_mem mem, ?_⟩
    intro t x label
    have pair : (t, x) ∈ obs := List.mem_flatMap.mpr ⟨_, mem, label⟩
    exact ⟨List.mem_map_of_mem pair, List.mem_map_of_mem pair⟩
  obtain ⟨state, var, thread⟩ := fact_support states ts vs support
    (show Fact M q s a c x from fact)
  have cursor : c ∈ cursors := by
    cases c with
    | thread t => exact List.mem_append_left _ (List.mem_map_of_mem (thread t rfl))
    | register b => exact List.mem_append_right _ (List.mem_map_of_mem (allRegs b))
  refine List.mem_flatMap.mpr ⟨q, state, List.mem_flatMap.mpr ⟨x, var,
    List.mem_flatMap.mpr ⟨a, allRegs a, List.mem_flatMap.mpr ⟨c, cursor,
      List.mem_map.mpr ⟨s, ?_, rfl⟩⟩⟩⟩⟩
  cases s <;> simp [statuses]

theorem saturation_of_wellFormed (M : Machine Q T X R) (wf : M.WellFormed) :
    ∃ n, ∀ key, Round M n key ↔ key.Holds M := by
  obtain ⟨keys, covers⟩ := keys_of_machine M wf
  exact finite_saturation M keys covers

/-- Proposition 3.9 at a single saturated round, with the graph premise of §3.3. -/
theorem correct_at_saturation (M : Machine Q T X R) (zero : A)
    (fresh : Unbounded A) (wf : M.WellFormed) (valid : ValidGraphs M) :
    ∃ n, (∀ key, Round M n key ↔ key.Holds M) ∧
      (M.ModelsWRA zero ↔ ∀ q, ¬ ReportsIn M n q) := by
  obtain ⟨n, fixed⟩ := saturation_of_wellFormed M wf
  refine ⟨n, fixed, ?_⟩
  rw [modelsWRA_iff_no_report M zero fresh wf valid]
  constructor
  · exact fun quiet q report ↦ quiet ⟨n, q, report⟩
  · rintro quiet ⟨m, q, s, t, x, a, write, thread | reg⟩
    · exact quiet q ⟨s, t, x, a, write, .inl ((fixed _).mpr (round_holds thread))⟩
    · exact quiet q ⟨s, t, x, a, write, .inr ((fixed _).mpr (round_holds reg))⟩

/-- Apply the hidden-read theorem after both preprocessing modules pass. -/
theorem correct_after_preprocessing (M : Machine Q T X R) (zero : A)
    (fresh : Unbounded A) (wf : M.WellFormed)
    (distinct : ∀ q s a, ¬ M.edge q (.copy a a) s)
    (ghost : ¬ GhostFailure M) (mismatch : ∀ q, ¬ MismatchFailureAt M q) :
    M.ModelsWRA zero ↔ ¬ ∃ n q, ReportsIn M n q :=
  modelsWRA_iff_no_report M zero fresh wf
    (validGraphs_of_no_preprocessing_failure distinct ghost mismatch)

end RA.Algorithm2
