import RAFormalization.Graph

/-! Choosing the last intervening write in a WRA witness. -/

namespace RA

/-- A nonempty path with no marked internal vertex. -/
inductive UnmarkedInterior (rel : Rel) (marked : Nat → Prop) : Rel where
  | edge : rel a b → UnmarkedInterior rel marked a b
  | tail : UnmarkedInterior rel marked a b → ¬ marked b → rel b c →
      UnmarkedInterior rel marked a c

theorem UnmarkedInterior.reach {rel : Rel} {marked : Nat → Prop}
    (path : UnmarkedInterior rel marked a b) : Reach rel a b := by
  induction path with
  | edge edge => exact .edge edge
  | tail _ _ edge ih => exact .tail ih edge

/-- Shift the intermediate witness to the last marked internal node of the path. -/
theorem Reach.lastMarked {rel : Rel} {marked : Nat → Prop}
    (first : Reach rel a m) (mark : marked m) (last : Reach rel m b) :
    ∃ pivot, marked pivot ∧ Reach rel a pivot ∧ UnmarkedInterior rel marked pivot b := by
  classical
  induction last with
  | edge edge =>
    exact ⟨_, mark, first, .edge edge⟩
  | @tail _ prev _ _ edge ih =>
    obtain ⟨pivot, mp, prefixPath, suffixPath⟩ := ih first mark
    by_cases mc : marked prev
    · exact ⟨prev, mc, prefixPath.trans suffixPath.reach, .edge edge⟩
    · exact ⟨pivot, mp, prefixPath, .tail suffixPath mc edge⟩

/-- A WRA violation can use a suffix from its intermediate write with no
further write on the same variable before the final read. -/
theorem Graph.wraWitness_lastWrite {X : Type} {g : Graph X} {writeOn : X → Nat → Prop}
    (bad : ¬ g.WRA writeOn) :
    ∃ x source pivot finalRead, writeOn x source ∧ writeOn x pivot ∧
      g.hb source pivot ∧ UnmarkedInterior (join g.po g.rf) (writeOn x) pivot finalRead ∧
      g.rf source finalRead := by
  obtain ⟨x, source, middle, finalRead, sw, mw, sm, mr, sr⟩ :=
    Classical.byContradiction bad
  obtain ⟨pivot, pw, sp, pr⟩ := Reach.lastMarked sm mw mr
  exact ⟨x, source, pivot, finalRead, sw, pw, sp, pr, sr⟩

end RA
