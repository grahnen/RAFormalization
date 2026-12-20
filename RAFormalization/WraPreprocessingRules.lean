import RAFormalization.WraConditions

/-! The two preprocessing modules of Figures 9 and 10. -/

namespace RA

variable {Q T X R : Type} [DecidableEq R]

/-- The register set associated with a state in Figure 9. -/
inductive GhostTuple (M : Machine Q T X R) : Q → R → Prop
  | read : M.edge q (.read t x a) s → GhostTuple M q a
  | copySource : M.edge q (.copy a b) s → a ≠ b → GhostTuple M s b → GhostTuple M q b
  | copyTarget : M.edge q (.copy a b) s → a ≠ b → GhostTuple M s a → GhostTuple M q b
  | readTransparent : M.edge q (.read t y a) s → GhostTuple M s b → GhostTuple M q b
  | writeTransparent : M.edge q (.write t y a) s → a ≠ b → GhostTuple M s b → GhostTuple M q b
  | copy : M.edge q (.copy a b) s → a ≠ b → GhostTuple M s c → GhostTuple M q c

/-- Rule 2 of Figure 9. -/
def GhostFailure (M : Machine Q T X R) : Prop :=
  ∃ a, GhostTuple M M.initial a

/-- The register–variable set associated with a state in Figure 10. -/
inductive MismatchTuple (M : Machine Q T X R) : Q → R → X → Prop
  | read : M.edge q (.read t x a) s → MismatchTuple M q a x
  | copySource : M.edge q (.copy a b) s → a ≠ b → MismatchTuple M s b x → MismatchTuple M q b x
  | copyTarget : M.edge q (.copy a b) s → a ≠ b → MismatchTuple M s a x → MismatchTuple M q b x
  | readTransparent : M.edge q (.read t y a) s → MismatchTuple M s b x → MismatchTuple M q b x
  | writeTransparent : M.edge q (.write t y a) s → a ≠ b → MismatchTuple M s b x → MismatchTuple M q b x
  | copy : M.edge q (.copy a b) s → a ≠ b → MismatchTuple M s c x → MismatchTuple M q c x

/-- Rule 2 of Figure 10. -/
def MismatchFailureAt (M : Machine Q T X R) (q : Q) : Prop :=
  ∃ s t y a x, M.edge q (.write t y a) s ∧ y ≠ x ∧ MismatchTuple M s a x

omit [DecidableEq R] in
/-- Erasing the variable maps the derivation in Figure 10 to Figure 9. -/
theorem MismatchTuple.toGhost {M : Machine Q T X R} {q a x}
    (tuple : MismatchTuple M q a x) : GhostTuple M q a := by
  induction tuple with
  | read edge => exact .read edge
  | copySource edge distinct _ ih => exact .copySource edge distinct ih
  | copyTarget edge distinct _ ih => exact .copyTarget edge distinct ih
  | readTransparent edge _ ih => exact .readTransparent edge ih
  | writeTransparent edge distinct _ ih => exact .writeTransparent edge distinct ih
  | copy edge distinct _ ih => exact .copy edge distinct ih

omit [DecidableEq R] in
/-- A tuple in Figure 9 originates at some read and inherits its variable
when interpreted as a tuple in Figure 10. -/
theorem GhostTuple.withVariable {M : Machine Q T X R} {q a}
    (tuple : GhostTuple M q a) : ∃ x, MismatchTuple M q a x := by
  induction tuple with
  | read edge => exact ⟨_, .read edge⟩
  | copySource edge distinct _ ih => exact ih.imp fun _ ↦ MismatchTuple.copySource edge distinct
  | copyTarget edge distinct _ ih => exact ih.imp fun _ ↦ MismatchTuple.copyTarget edge distinct
  | readTransparent edge _ ih => exact ih.imp fun _ ↦ MismatchTuple.readTransparent edge
  | writeTransparent edge distinct _ ih =>
    exact ih.imp fun _ ↦ MismatchTuple.writeTransparent edge distinct
  | copy edge distinct _ ih => exact ih.imp fun _ ↦ MismatchTuple.copy edge distinct

/-- Following the origin of a live register derives a Figure 10 tuple
when every copy has distinct source and destination. -/
theorem MismatchTuple.of_live {M : Machine Q T X R}
    (distinct : ∀ q s a, ¬ M.edge q (.copy a a) s) {q a x}
    (live : Live M q a x) : MismatchTuple M q a x := by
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

/-- Detection direction of Proposition 3.3 for distinct copy operands. -/
theorem GhostRead.detected {M : Machine Q T X R}
    (ghost : GhostRead M) (distinct : ∀ q s a, ¬ M.edge q (.copy a a) s) :
    GhostFailure M := by
  obtain ⟨a, _, live⟩ := ghost.initialOrigin
  exact ⟨a, (MismatchTuple.of_live distinct live).toGhost⟩

/-- Detection direction of Proposition 3.4 for distinct copy operands. -/
theorem MismatchUnsafe.detected {M : Machine Q T X R}
    (mismatch : MismatchUnsafe M) (distinct : ∀ q s a, ¬ M.edge q (.copy a a) s) :
    ∃ q, MismatchFailureAt M q := by
  obtain ⟨_, q, s, t, y, a, x, _, edge, different, live⟩ := mismatch
  exact ⟨q, s, t, y, a, x, edge, different, MismatchTuple.of_live distinct live⟩

theorem validGraphs_of_no_preprocessing_failure {M : Machine Q T X R}
    (distinct : ∀ q s a, ¬ M.edge q (.copy a a) s) (ghost : ¬ GhostFailure M)
    (mismatch : ∀ q, ¬ MismatchFailureAt M q) : ValidGraphs M :=
  validGraphs_iff_matchingOrigins.mpr ⟨
    fun ⟨a, _, live⟩ ↦ ghost ⟨a, (MismatchTuple.of_live distinct live).toGhost⟩,
    fun bad ↦ (bad.detected distinct).elim mismatch⟩

end RA
