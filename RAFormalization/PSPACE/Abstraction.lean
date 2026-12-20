import RAFormalization.Machine

/-! Abstract read values and the cut in Section 4.2. -/

namespace RA

variable {Q T X R A B : Type} [DecidableEq R]

/-- The observations of a suffix are functions of its starting store. -/
def readValues (mem : R → A) : List (Input T X R A) → List A
  | [] => []
  | step :: tail =>
    match step.1 with
    | .read _ _ src => mem src :: readValues (execute mem step) tail
    | _ => readValues (execute mem step) tail

theorem readValues_map (f : A → B) (mem : R → A) (xs : List (Input T X R A)) :
    readValues (fun a ↦ f (mem a)) (xs.map fun x ↦ (x.1, f x.2)) =
      (readValues mem xs).map f := by
  induction xs generalizing mem with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨op, v⟩
    have stepMap := execute_map f mem (op, v)
    change execute (fun a ↦ f (mem a)) (op, f v) = _ at stepMap
    cases op <;> simp only [List.map_cons, readValues, stepMap, ih]

/-- The control and abstract-value preservation used in the cut of Lemma 4.5. -/
theorem cut {M : Machine Q T X R} {q : Q} (mem : R → A) (f : A → B)
    (pre hole post : List (Input T X R A))
    (sameState : ∃ s, Path M M.initial pre s ∧ Path M s hole s ∧ Path M s post q)
    (sameStore : (fun a ↦ f (replay mem (pre ++ hole) a)) =
      fun a ↦ f (replay mem pre a)) :
    Path M M.initial (pre ++ post) q ∧
      (readValues (replay mem (pre ++ hole)) post).map f =
        (readValues (replay mem pre) post).map f := by
  obtain ⟨_, first, _, last⟩ := sameState
  refine ⟨first.append last, ?_⟩
  rw [← readValues_map, ← readValues_map, sameStore]

end RA
