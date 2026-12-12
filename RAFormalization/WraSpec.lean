import RAFormalization.Trace

/-! Machine-level WRA and the run-witness reduction in Sections 2.4 and 3.3. -/

namespace RA

variable {Q T X R A : Type} [DecidableEq R]

/-- Definition 5 for an observable trace, under the paper's no-initial-read convention. -/
def TraceWRA (es : List (Event T X A)) : Prop :=
  ∃ rf, ReadsFrom es rf ∧ (traceGraph es rf).WRA (writeOn es)

/-- Definition 5 for all initialized runs over a specified data domain. -/
def Machine.ModelsWRA (M : Machine Q T X R) (zero : A) : Prop :=
  ∀ {q xs}, Path M M.initial xs q → TraceWRA (events (fun _ ↦ zero) xs)

/-- The witness used in Proposition 3.7 after preprocessing. -/
def BadWitness (es : List (Event T X A)) (rf : Rel) : Prop :=
  ∃ x w m r, w < m ∧ m < r ∧ writeOn es x w ∧ writeOn es x m ∧
    (traceGraph es rf).hb w m ∧ (traceGraph es rf).hb m r ∧ rf w r

theorem traceWRA_iff_no_witness {es : List (Event T X A)} {rf : Rel}
    (valid : ReadsFrom es rf) (unique : ∀ rf', ReadsFrom es rf' → rf' = rf) :
    TraceWRA es ↔ ¬ BadWitness es rf := by
  have forward := traceGraph_forward valid
  constructor
  · rintro ⟨rf', valid', good⟩
    rw [unique rf' valid'] at good
    rintro ⟨x, w, m, r, _, _, wWrite, mWrite, first, last, source⟩
    exact good.2 ⟨x, w, m, r, wWrite, mWrite, first, last, source⟩
  · intro safe
    refine ⟨rf, valid, forward.acyclic, ?_⟩
    rintro ⟨x, w, m, r, wWrite, mWrite, first, last, source⟩
    exact safe ⟨x, w, m, r, first.forward forward, last.forward forward,
      wWrite, mWrite, first, last, source⟩

/-- The tagged replay of an initialized run. The data domain stores the tag and the value. -/
def taggedEvents (zero : A) (xs : List (Input T X R A)) : List (Event T X (Nat × A)) :=
  events (fun _ ↦ (0, zero)) (tag 1 xs)

/-- After the well-formedness checks, it suffices to exclude the bad pattern
on tagged runs. This is the graph-level reduction used by Proposition 3.9. -/
theorem Machine.noTaggedWitness_iff (M : Machine Q T X R) (zero : A)
    (valid : ∀ {q xs}, Path M M.initial xs q →
      ∃ rf, ReadsFrom (taggedEvents zero xs) rf) :
    (∀ {q xs}, Path M M.initial xs q → TraceWRA (taggedEvents zero xs)) ↔
      ¬ ∃ (q : Q) (xs : List (Input T X R A)), ∃ rf,
        Path M M.initial xs q ∧ ReadsFrom (taggedEvents zero xs) rf ∧
          BadWitness (taggedEvents zero xs) rf := by
  constructor
  · rintro all ⟨q, xs, rf, path, wellFormed, bad⟩
    have unique : ∀ rf', ReadsFrom (taggedEvents zero xs) rf' → rf' = rf :=
      fun _ h ↦ tagged_rf_unique _ xs 1 h wellFormed
    exact (traceWRA_iff_no_witness wellFormed unique).mp (all path) bad
  · intro safe q xs path
    obtain ⟨rf, wellFormed⟩ := valid path
    have unique : ∀ rf', ReadsFrom (taggedEvents zero xs) rf' → rf' = rf :=
      fun _ h ↦ tagged_rf_unique _ xs 1 h wellFormed
    exact (traceWRA_iff_no_witness wellFormed unique).mpr
      (fun bad ↦ safe ⟨q, xs, rf, path, wellFormed, bad⟩)

/-- The data-independent machine satisfies WRA over all data domains if its
tagged runs do. The reverse implication uses the product data domain. -/
theorem Machine.modelsAllWRA_iff_tagged (M : Machine Q T X R) :
    (∀ (A : Type) (zero : A), M.ModelsWRA zero) ↔
      ∀ (A : Type) (zero : A) {q xs}, Path M M.initial xs q →
        TraceWRA (taggedEvents zero xs) := by
  constructor
  · intro all A zero q xs h
    exact all (Nat × A) (0, zero) (h.tag 1)
  · intro all A zero q xs h
    exact tagged_consistent_forget xs zero Graph.WRA (all A zero h)

end RA
