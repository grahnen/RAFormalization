import RAFormalization.Semantics

/-! Lemma 2.3. Encode a finite set of tagged values in the original data domain. -/

namespace RA

variable {Q T X R A B : Type} [DecidableEq R]

/-- The fresh values needed by Lemma 2.3 exist outside any finite list. -/
def Unbounded (A : Type) : Prop := ∀ xs : List A, ∃ a, a ∉ xs

private theorem encode_values (fresh : Unbounded A) (zero : A) (z : B) (values : List B) :
    ∃ (enc : B → A) (dec : A → B), enc z = zero ∧ dec zero = z ∧
      ∀ b ∈ values, dec (enc b) = b := by
  classical
  induction values with
  | nil => exact ⟨fun _ ↦ zero, fun _ ↦ z, rfl, rfl, by simp⟩
  | cons b values ih =>
    obtain ⟨enc, dec, init, back, inv⟩ := ih
    by_cases old : b = z ∨ b ∈ values
    · refine ⟨enc, dec, init, back, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | later
      · rcases old with rfl | mem
        · rw [init, back]
        · exact inv _ mem
      · exact inv _ later
    obtain ⟨a, unused⟩ := fresh (zero :: values.map enc)
    have nz : z ≠ b := fun eq ↦ old (.inl eq.symm)
    have na : zero ≠ a := fun eq ↦ unused (eq ▸ List.mem_cons_self)
    refine ⟨fun c ↦ if c = b then a else enc c, fun v ↦ if v = a then b else dec v,
      by simp [nz, init], by simp [na, back], ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | later
    · simp
    · have ne : c ≠ b := fun eq ↦ old (.inr (eq ▸ later))
      have seen : enc c ≠ a := fun eq ↦ unused
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, later, eq⟩))
      simp [ne, seen, inv c later]

/-- A single proof covers the three tests in Definition 4. -/
def Consistent (test : Graph X → (X → Nat → Prop) → Prop) (es : List (Event T X A)) : Prop :=
  ∃ rf, ReadsFrom es rf ∧ test (traceGraph es rf) (writeOn es)

theorem Consistent.map {test : Graph X → (X → Nat → Prop) → Prop}
    {es : List (Event T X A)} (h : Consistent test es) (f : A → B) :
    Consistent test (es.map (Event.map f)) := by
  obtain ⟨rf, valid, good⟩ := h
  exact ⟨rf, valid.map f, by rw [traceGraph_map, writeOn_map]; exact good⟩

/-- Encode only the finitely many payloads in a given run and decode its
consistent graph. The initial value is preserved in both directions. -/
theorem Machine.consistent_iff_all (M : Machine Q T X R) (zero : A) (fresh : Unbounded A)
    (test : Graph X → (X → Nat → Prop) → Prop) :
    (∀ {q xs}, Path M M.initial xs q → Consistent test (events (fun _ ↦ zero) xs)) ↔
    ∀ (B : Type) (z : B) {q xs}, Path M M.initial xs q →
      Consistent test (events (fun _ ↦ z) xs) := by
  refine ⟨?_, fun all ↦ all A zero⟩
  intro safe B z q xs path
  obtain ⟨enc, dec, _, back, inv⟩ := encode_values fresh zero z (xs.map Prod.snd)
  have h := (safe (path.mapValues enc)).map dec
  have restore : (xs.map fun s ↦ (s.1, enc s.2)).map (fun s ↦ (s.1, dec s.2)) = xs := by
    rw [List.map_map]
    apply Eq.trans _ (List.map_id xs)
    apply List.map_congr_left
    intro s member
    simp [inv s.2 (List.mem_map_of_mem member)]
  rw [← events_map, restore, back] at h
  exact h

theorem Machine.modelsWRA_iff_all (M : Machine Q T X R) (zero : A) (fresh : Unbounded A) :
    M.ModelsWRA zero ↔ ∀ (B : Type) (z : B), M.ModelsWRA z :=
  M.consistent_iff_all zero fresh Graph.WRA

/-- The finite encoding preserves equality tests between observed values. -/
private theorem differentiated_map {es : List (Event T X A)} (distinct : Differentiated es)
    (enc : A → B) (dec : B → A) (inv : ∀ e ∈ es, dec (enc e.value) = e.value) :
    Differentiated (es.map (Event.map enc)) := by
  intro i j w w' hi hj wk wk' var eq
  rw [List.getElem?_map] at hi hj
  obtain ⟨e, atI, rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨e', atJ, rfl⟩ := Option.map_eq_some_iff.mp hj
  apply distinct i j e e' atI atJ wk wk' var
  exact (inv e (List.mem_of_getElem? atI)).symm.trans
    ((congrArg dec eq).trans (inv e' (List.mem_of_getElem? atJ)))

theorem tagged_differentiated (zero : A) (xs : List (Input T X R A)) :
    Differentiated (taggedEvents zero xs) := by
  intro i j e e' hi hj wk wk' _ eq
  exact tagged_writes_unique _ xs 1 hi hj wk wk' (congrArg Prod.fst eq)

/-- Lemma 2.3 in a fixed data domain. Differentiate, apply the hypothesis,
decode the observed values, and erase the position tags. -/
theorem Machine.consistent_iff_differentiated (M : Machine Q T X R) (zero : A)
    (fresh : Unbounded A) (test : Graph X → (X → Nat → Prop) → Prop) :
    (∀ {q xs}, Path M M.initial xs q → Consistent test (events (fun _ ↦ zero) xs)) ↔
    ∀ {q xs}, Path M M.initial xs q → Differentiated (events (fun _ ↦ zero) xs) →
      Consistent test (events (fun _ ↦ zero) xs) := by
  refine ⟨fun h _ _ path _ ↦ h path, ?_⟩
  intro safe q xs path
  let es := taggedEvents zero xs
  obtain ⟨enc, dec, init, _, inv⟩ := encode_values fresh zero (0, zero) (es.map Event.value)
  have inverse (e) (member : e ∈ es) : dec (enc e.value) = e.value :=
    inv _ (List.mem_map_of_mem member)
  have encoded : events (fun _ ↦ zero) ((tag 1 xs).map fun s ↦ (s.1, enc s.2)) =
      es.map (Event.map enc) := by
    unfold es taggedEvents
    rw [← events_map, init]
  have good := safe ((path.tag 1).mapValues enc)
  rw [encoded] at good
  have decoded := (good (differentiated_map (tagged_differentiated zero xs) enc dec inverse)).map dec
  have restore : (es.map (Event.map enc)).map (Event.map dec) = es := by
    rw [List.map_map]
    apply Eq.trans _ (List.map_id es)
    apply List.map_congr_left
    intro e h
    simp [Event.map, inverse e h]
  rw [restore] at decoded
  exact tagged_consistent_forget xs zero test decoded

theorem Machine.modelsWRA_iff_differentiated (M : Machine Q T X R) (zero : A)
    (fresh : Unbounded A) :
    M.ModelsWRA zero ↔ ∀ {q xs}, Path M M.initial xs q →
      Differentiated (events (fun _ ↦ zero) xs) → TraceWRA (events (fun _ ↦ zero) xs) :=
  M.consistent_iff_differentiated zero fresh Graph.WRA

theorem Machine.modelsRA_iff_differentiated (M : Machine Q T X R) (zero : A)
    (fresh : Unbounded A) :
    M.ModelsRA zero ↔ ∀ {q xs}, Path M M.initial xs q →
      Differentiated (events (fun _ ↦ zero) xs) → TraceRA (events (fun _ ↦ zero) xs) :=
  M.consistent_iff_differentiated zero fresh (fun g _ ↦ g.RA)

theorem Machine.modelsSRA_iff_differentiated (M : Machine Q T X R) (zero : A)
    (fresh : Unbounded A) :
    M.ModelsSRA zero ↔ ∀ {q xs}, Path M M.initial xs q →
      Differentiated (events (fun _ ↦ zero) xs) → TraceSRA (events (fun _ ↦ zero) xs) :=
  M.consistent_iff_differentiated zero fresh (fun g _ ↦ g.SRA)

end RA
