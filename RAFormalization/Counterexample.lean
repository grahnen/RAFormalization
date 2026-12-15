import RAFormalization.Machine

/-! Figure 9, rule 7 needs its tracked register to differ from the copy destination. -/

namespace RA

namespace Figure9

/-- The only complete path writes register true, copies it to false, then reads false. -/
inductive Edge : Nat → Op Unit Unit Bool → Nat → Prop
  | write : Edge 0 (.write () () true) 1
  | copy : Edge 1 (.copy false true) 2
  | read : Edge 2 (.read () () false) 3

def machine : Machine Nat Unit Unit Bool := ⟨0, Edge⟩

theorem printed_unsafe : PrintedLive machine machine.initial false () := by
  apply PrintedLive.writeTransparent Edge.write (by decide)
  exact .copy Edge.copy (by decide) (.read Edge.read)

private theorem no_live_initial {a : Bool} : ¬ Live machine machine.initial a () := by
  change ¬ Live machine 0 a ()
  intro h
  cases h with
  | read edge => cases edge
  | back edge hw h =>
    cases edge
    cases h with
    | read edge => cases edge
    | back edge hc h =>
      cases edge
      cases h with
      | back edge _ h =>
        cases edge
        cases h with
        | read edge => cases edge
        | back edge _ _ => cases edge
      | read edge =>
        cases edge
        simp [predecessor] at hw hc
        simp [hc] at hw

/-- The printed rules flag a machine with no read of an initial register value. -/
theorem rule7_counterexample :
    (∃ a, PrintedLive machine machine.initial a ()) ∧
      ¬ ∃ (xs : List (Input Unit Unit Bool Unit)), ∃ s s' t x a,
        Path machine machine.initial xs s ∧ machine.edge s (.read t x a) s' ∧
        (origin xs a).isSome := by
  refine ⟨⟨false, printed_unsafe⟩, ?_⟩
  intro ghost
  obtain ⟨a, x, h⟩ := (ghost_unsafe_iff machine).mpr ghost
  cases x
  exact no_live_initial h

end Figure9
end RA
