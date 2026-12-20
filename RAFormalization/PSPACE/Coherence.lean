import RAFormalization.Differentiation

/-! Coherence constraints for the single variable in Section 4.1. -/

namespace RA

theorem Graph.ra_iff_sra_unit (g : Graph Unit) : g.RA ↔ g.SRA := by
  refine ⟨?_, Graph.SRA.toRA⟩
  intro safe a path
  exact safe () a (path.mono (by
    intro i j edge
    rcases edge with hb | ⟨⟨⟩, co⟩
    · exact .inl hb
    · exact .inr co))

theorem traceGraph_co_iff {es : List (Event T X A)} {rf : Rel}
    (valid : ReadsFrom es rf) :
    (traceGraph es rf).co x b a ↔
      writeOn es x b ∧ writeOn es x a ∧ b ≠ a ∧
        ∃ r, (traceGraph es rf).hb b r ∧ rf a r :=
  Graph.required_iff (traceGraph_forward valid)

end RA
