import RAFormalization.WraPreprocessing
import RAFormalization.AliasCompleteness
import RAFormalization.CopyAlias
import RAFormalization.Figure11

namespace RA.Algorithm2

/-- The original three-register regression is one instance of this pattern. -/
theorem detects_alias_witness : Unsafe AliasCompleteness.machine :=
  unsafe_of_copy_read_write (.nil _) AliasCompleteness.Edge.source
    AliasCompleteness.Edge.copy AliasCompleteness.Edge.bridge
    AliasCompleteness.Edge.intermediate AliasCompleteness.Edge.final (by decide) (by decide)

/-- Without an intervening write, Rule 5 and a merging copy stay visible. -/
theorem rejects_alias_false_positive : ¬ Unsafe CopyAlias.machine := by
  have invariant {q phase a cursor x} (fact : Fact CopyAlias.machine q phase a cursor x) :
      q ≠ 0 → phase = .visible := by
    induction fact with
    | seed _ => exact fun _ ↦ rfl
    | step edge scan _ ih =>
      intro nz
      cases edge <;> first | contradiction | specialize ih (by decide)
      all_goals cases scan <;> first | exact ih | contradiction
  rintro ⟨_, _, _, _, _, _, _, edge, fact⟩
  cases edge
  rcases fact with fact | fact <;> cases invariant fact (by decide)

theorem printed_not_sound :
    Figure11.Unsafe ∧ Figure11.machine.ModelsWRA (0 : Nat) :=
  ⟨Figure11.algorithm2_unsafe, fun path ↦ Figure11.machine_wra 0 path⟩

variable {Q T X R : Type} [DecidableEq R]

/-- Regression for the spurious Rule 6(b) path in the printed system. -/
theorem rejects_rule6_false_positive : ¬ Unsafe Figure11.machine :=
  sound _ (fun _ zero _ _ path ↦ Figure11.machine_wra zero path)

end RA.Algorithm2
