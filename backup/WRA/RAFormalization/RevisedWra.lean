import RAFormalization.Trace

/-! Local correctness of the distinct-write and established-path obligations. -/

namespace RA

inductive ReadObligation where
  | findIntermediate
  | reachIntermediate
  deriving DecidableEq

variable {R : Type} [DecidableEq R]

/-- A copy replaces occurrences of its destination with its source in a backward search. -/
def copyRegister (dst src reg : R) : R :=
  if reg = dst then src else reg

/-- A search for an intermediate write needs distinct origins. After finding the
intermediate write, the earlier read may instead link back to the final read's source. -/
def ReadObligation.accepts (phase : ReadObligation) (target earlier : Nat) : Prop :=
  phase = .reachIntermediate ∨ target ≠ earlier

theorem copy_obligation_iff (phase : ReadObligation) (mem : R → Nat)
    (dst src target earlier : R) :
    phase.accepts (update mem dst (mem src) target) (update mem dst (mem src) earlier) ↔
    phase.accepts (mem (copyRegister dst src target)) (mem (copyRegister dst src earlier)) := by
  have same (r : R) : update mem dst (mem src) r = mem (copyRegister dst src r) := by
    by_cases h : r = dst <;> simp [update, copyRegister, h]
  rw [same, same]

/-- The two phases make opposite decisions on aliased registers for different reasons. -/
theorem merged_copy_obligation (mem : R → Nat) (dst src target earlier : R)
    (merged : copyRegister dst src target = copyRegister dst src earlier) :
    ¬ ReadObligation.findIntermediate.accepts
        (update mem dst (mem src) target) (update mem dst (mem src) earlier) ∧
      ReadObligation.reachIntermediate.accepts
        (update mem dst (mem src) target) (update mem dst (mem src) earlier) := by
  rw [copy_obligation_iff, copy_obligation_iff, merged]
  simp [ReadObligation.accepts]

theorem Reach.trans {rel : Rel} (ab : Reach rel a b) (bc : Reach rel b c) :
    Reach rel a c := by
  induction bc with
  | edge e => exact .tail ab e
  | tail _ edge ih => exact .tail (ih ab) edge

/-- When the intermediate write is already known, the earlier reads-from edge can
supply the first hop of the forbidden WRA path. -/
theorem Graph.bad_of_read_link {X : Type} {g : Graph X} {writeOn : X → Nat → Prop}
    {x : X} {source middle earlyRead finalRead : Nat}
    (sourceWrite : writeOn x source) (middleWrite : writeOn x middle)
    (earlyRF : g.rf source earlyRead) (earlyHB : g.hb earlyRead middle)
    (lateHB : g.hb middle finalRead) (lateRF : g.rf source finalRead) :
    ¬ g.WRA writeOn := by
  intro good
  have first : g.hb source earlyRead := .edge (.inr earlyRF)
  exact good.2 ⟨x, source, middle, finalRead, sourceWrite, middleWrite,
    first.trans earlyHB, lateHB, lateRF⟩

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
    (forward : Forward (join g.po g.rf)) (bad : ¬ g.WRA writeOn) :
    ∃ x source pivot finalRead, writeOn x source ∧ writeOn x pivot ∧
      g.hb source pivot ∧ UnmarkedInterior (join g.po g.rf) (writeOn x) pivot finalRead ∧
      g.rf source finalRead := by
  classical
  have h : ∃ x source middle finalRead, writeOn x source ∧ writeOn x middle ∧
      g.hb source middle ∧ g.hb middle finalRead ∧ g.rf source finalRead := by
    by_cases yes : ∃ x source middle finalRead, writeOn x source ∧ writeOn x middle ∧
        g.hb source middle ∧ g.hb middle finalRead ∧ g.rf source finalRead
    · exact yes
    · exact False.elim (bad ⟨forward.acyclic, yes⟩)
  obtain ⟨x, source, middle, finalRead, sw, mw, sm, mr, sr⟩ := h
  obtain ⟨pivot, pw, sp, pr⟩ := Reach.lastMarked sm mw mr
  exact ⟨x, source, pivot, finalRead, sw, pw, sp, pr, sr⟩

end RA
