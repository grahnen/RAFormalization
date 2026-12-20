import RAFormalization.WraScanCompleteness
import RAFormalization.WraWitnessPath

/-! Normal forms for the two graph segments traversed by the complete scan. -/

namespace RA.Algorithm2

/-- Reveal the last edge of a path with no marked interior vertex. -/
theorem unmarked_last_edge {rel : Rel} {marked : Nat → Prop} {a b : Nat}
    (path : UnmarkedInterior rel marked a b) :
    ∃ penultimate, (penultimate = a ∨
      UnmarkedInterior rel marked a penultimate ∧ ¬ marked penultimate) ∧
      rel penultimate b := by
  cases path with
  | edge edge => exact ⟨a, .inl rfl, edge⟩
  | tail prefixPath unmarked edge => exact ⟨_, .inr ⟨prefixPath, unmarked⟩, edge⟩

/-- A canonical WRA witness reaches its final read by program order.
The only reads-from edge into that read comes from its source write,
strictly before the selected intermediate write. -/
theorem final_edge_is_po {T X A : Type} {es : List (Event T X A)} {rf : Rel}
    (valid : ReadsFrom es rf) {source middle finalRead : Nat} {x : X}
    (first : (traceGraph es rf).hb source middle)
    (last : UnmarkedInterior (join (programOrder es) rf) (writeOn es x) middle finalRead)
    (sourceRead : rf source finalRead) :
    ∃ penultimate, (penultimate = middle ∨
      UnmarkedInterior (join (programOrder es) rf) (writeOn es x) middle penultimate ∧
        ¬ writeOn es x penultimate) ∧ programOrder es penultimate finalRead := by
  obtain ⟨p, prefixPath, edge⟩ := unmarked_last_edge last
  refine ⟨p, prefixPath, ?_⟩
  rcases edge with po | otherSource
  · exact po
  · obtain ⟨_, _, _, read, found, _, kind, _, _⟩ := valid.1 _ _ sourceRead
    obtain ⟨k, _, unique⟩ := valid.2 _ _ (Option.mem_def.mp found) kind
    have same : p = source := (unique _ otherSource).trans (unique _ sourceRead).symm
    have forward := traceGraph_forward valid
    have order := first.forward forward
    rcases prefixPath with equal | ⟨rest, _⟩
    · omega
    · have after := rest.reach.forward forward
      omega

/-- The normal form used by the backward scan: choose the last intermediate
write on x along the happens-before witness and enter the final read by po. -/
theorem badWitness_normal_form {T X A : Type} {es : List (Event T X A)} {rf : Rel}
    (valid : ReadsFrom es rf) (bad : BadWitness es rf) :
    ∃ x source middle penultimate finalRead,
      writeOn es x source ∧ writeOn es x middle ∧ (traceGraph es rf).hb source middle ∧
      (penultimate = middle ∨
        UnmarkedInterior (join (programOrder es) rf) (writeOn es x) middle penultimate ∧
          ¬ writeOn es x penultimate) ∧
      programOrder es penultimate finalRead ∧ rf source finalRead := by
  obtain ⟨x, w, m, r, _, _, sw, mw, first, last, src⟩ := bad
  obtain ⟨pivot, pw, before, after⟩ := Reach.lastMarked first mw last
  obtain ⟨p, path, po⟩ := final_edge_is_po valid before after src
  exact ⟨x, w, pivot, p, r, sw, pw, before, path, po, src⟩

end RA.Algorithm2
