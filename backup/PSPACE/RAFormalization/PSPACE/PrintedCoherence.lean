import RAFormalization.WraSpec

/-! The displayed coherence update of Figure 6 tests reachability in the old
graph. Under that update, every trace admitting a reads-from relation passes RA. -/

namespace RA

theorem Graph.required_empty (g : Graph X) (writeOn : X → Nat → Prop)
    (x : X) (i j : Nat) : ¬ g.required writeOn x i j := by
  rintro ⟨_, _, _, c, _, _, _, reaches⟩
  have target_bound : ∀ {a b}, Reach (restrict c (join g.po g.rf)) a b → b < c := by
    intro a b path
    cases path with
    | edge edge => exact edge.2.2
    | tail _ edge => exact edge.2.2
  exact Nat.lt_irrefl c (target_bound reaches)

theorem traceRA_iff_readsFrom {es : List (Event T X A)} :
    TraceRA es ↔ ∃ rf, ReadsFrom es rf := by
  constructor
  · rintro ⟨rf, valid, _⟩
    exact ⟨rf, valid⟩
  · rintro ⟨rf, valid⟩
    have forward := traceGraph_forward valid
    refine ⟨rf, valid, forward.acyclic, fun x ↦ Forward.acyclic ?_⟩
    rintro i j (hb | co)
    · exact forward i j hb
    · exact False.elim (Graph.required_empty _ _ x i j co)

/-- Chronological order on the writes to each variable extends the empty
printed constraints and passes RA. This also covers the paper's requirement
that a run admit a total coherence extension. -/
theorem printed_chronological_co_RA {es : List (Event T X A)} {rf : Rel}
    (valid : ReadsFrom es rf) :
    ({ traceGraph es rf with
      co := fun x i j ↦ writeOn es x i ∧ writeOn es x j ∧ i < j } : Graph X).RA := by
  have forward := traceGraph_forward valid
  refine ⟨forward.acyclic, fun _ ↦ Forward.acyclic ?_⟩
  rintro i j (hb | ⟨_, _, lt⟩)
  · exact forward i j hb
  · exact lt

end RA
