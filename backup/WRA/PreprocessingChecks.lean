import RAFormalization.WraPreprocessingRules

/-! Independent checks of the two copy cases in Figures 9 and 10. -/

namespace RA.Archive

namespace Destination

inductive Edge : Nat → Op Unit Bool Bool → Nat → Prop
  | start : Edge 0 (.write () false false) 1
  | write : Edge 1 (.write () true true) 2
  | copy : Edge 2 (.copy false true) 3
  | read : Edge 3 (.read () true false) 4

def M : Machine Nat Unit Bool Bool := ⟨0, Edge⟩
def N : Machine Nat Unit Bool Bool := ⟨1, fun q op s ↦ Edge q op s ∧ q ≠ 0⟩

theorem ghost_flag : GhostFailure N :=
  ⟨false, .writeTransparent ⟨.write, by decide⟩ (by decide)
    (.copy ⟨.copy, by decide⟩ (by decide) (.read ⟨.read, by decide⟩))⟩

theorem mismatch_flag : MismatchFailureAt M 0 :=
  ⟨1, (), false, false, true, Edge.start, by decide,
    .writeTransparent Edge.write (by decide) (.copy Edge.copy (by decide) (.read Edge.read))⟩

private theorem at_two {a x} (live : Live M 2 a x) : a = true ∧ x = true := by
  cases live with
  | read edge => cases edge
  | back edge pred live =>
    cases edge
    cases live with
    | read edge =>
      cases edge
      simp [predecessor] at pred
      exact ⟨pred, rfl⟩
    | back edge _ live =>
      cases edge
      cases live with
      | read edge => cases edge
      | back edge => cases edge

private theorem at_one {a x} (live : Live M 1 a x) : False := by
  cases live with
  | read edge => cases edge
  | back edge pred live =>
    cases edge
    obtain ⟨rfl, _⟩ := at_two live
    simp [predecessor] at pred

theorem no_mismatch : ¬ MismatchUnsafe M := by
  rintro ⟨_, _, _, _, _, _, _, _, edge, ne, live⟩
  cases edge with
  | start => exact at_one live
  | write => exact ne (at_two live).2.symm

private theorem lift_live {q a x} (live : Live N q a x) : Live M q a x := by
  induction live with
  | read edge => exact .read edge.1
  | back edge pred _ ih => exact .back edge.1 pred ih

theorem no_ghost : ¬ GhostRead N := by
  intro ghost
  obtain ⟨_, _, live⟩ := ghost.initialOrigin
  exact at_one (lift_live live)

end Destination

namespace Identity

inductive Edge : Nat → Op Unit Bool Bool → Nat → Prop
  | start : Edge 0 (.write () false false) 1
  | copy : Edge 1 (.copy true true) 2
  | read : Edge 2 (.read () true false) 3

def M : Machine Nat Unit Bool Bool := ⟨0, Edge⟩
def N : Machine Nat Unit Bool Bool := ⟨1, fun q op s ↦ Edge q op s ∧ q ≠ 0⟩

theorem ghost : GhostRead N := by
  refine ⟨[(.copy true true, ())], 2, 3, (), true, false,
    .cons ⟨.copy, by decide⟩ (.nil _), ⟨.read, by decide⟩, ?_⟩
  simp [Op.assigns]

theorem mismatch : MismatchUnsafe M :=
  ⟨[], 0, 1, (), false, false, true, .nil _, Edge.start, by decide,
    .back Edge.copy rfl (.read Edge.read)⟩

theorem no_ghost_report : ¬ GhostFailure N := by
  rintro ⟨a, tuple⟩
  change GhostTuple N 1 a at tuple
  cases tuple with
  | read edge | writeTransparent edge | readTransparent edge => cases edge.1
  | copySource edge ne | copyTarget edge ne | copy edge ne => cases edge.1; exact ne rfl

theorem no_mismatch_report (q : Nat) : ¬ MismatchFailureAt M q := by
  rintro ⟨_, _, _, _, _, edge, _, tuple⟩
  cases edge
  cases tuple with
  | read edge | writeTransparent edge | readTransparent edge => cases edge
  | copySource edge ne | copyTarget edge ne | copy edge ne => cases edge <;> exact ne rfl

end Identity
end RA.Archive
