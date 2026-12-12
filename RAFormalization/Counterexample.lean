import RAFormalization.Machine

/-! Figure 9, rule 7 needs its tracked register to differ from the copy destination. -/

namespace RA

/-- The printed propagation rules, with rule 7 allowing any tracked register. -/
inductive PrintedLive {Q T X R : Type} [DecidableEq R] (M : Machine Q T X R) :
    Q → R → X → Prop
  | read {q s t x a} : M.edge q (.read t x a) s → PrintedLive M q a x
  | back {q s op a b x} : M.edge q op s → predecessor op a = some b →
      PrintedLive M s a x → PrintedLive M q b x
  | copy {q s dst src a x} : M.edge q (.copy dst src) s → dst ≠ src →
      PrintedLive M s a x → PrintedLive M q a x

namespace Figure9

/-- The only complete path writes register true, copies it to false, then reads false. -/
inductive Edge : Nat → Op Unit Unit Bool → Nat → Prop
  | write : Edge 0 (.write () () true) 1
  | copy : Edge 1 (.copy false true) 2
  | read : Edge 2 (.read () () false) 3

def machine : Machine Nat Unit Unit Bool := ⟨0, Edge⟩

theorem printed_unsafe : PrintedLive machine machine.initial false () := by
  apply PrintedLive.back Edge.write (a := false) rfl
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
