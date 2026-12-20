import RAFormalization.PSPACE.Output

/-! The cycle formed by the output reads of a common accepted word. -/

namespace RA.PSPACE

variable {n : Nat} {es : List (Event (Thread n) Unit Nat)}

private def nilWrite (n : Nat) : Event (Thread n) Unit Nat :=
  ⟨.write, none, (), nilValue n⟩

def outputTrace (es : List (Event (Thread n) Unit Nat)) : List (Event (Thread n) Unit Nat) :=
  (es ++ [nilWrite n]) ++ List.ofFn successorRead

private theorem readAt (writes : InitializationWrites n es) (i : Fin n) :
    (outputTrace es)[2 * n + 1 + i.val]? = some (successorRead i) := by
  unfold outputTrace
  have len : (es ++ [nilWrite n]).length = 2 * n + 1 := by simp [writes.length]
  rw [List.getElem?_append_right (by rw [len]; omega), len]
  simp [i.isLt]

private theorem firstAt (writes : InitializationWrites n es) (i : Fin n) :
    (outputTrace es)[2 * i.val]? = some (firstWrite i) := by
  have before : 2 * i.val < es.length := by rw [writes.length]; have := i.isLt; omega
  unfold outputTrace
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left before]
  exact writes.first i i.isLt

private theorem secondAt (writes : InitializationWrites n es) (i : Fin n) :
    (outputTrace es)[2 * i.val + 1]? = some (secondWrite i) := by
  have before : 2 * i.val + 1 < es.length := by rw [writes.length]; have := i.isLt; omega
  unfold outputTrace
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left before]
  exact writes.second i i.isLt

theorem outputTrace_writeValue (writes : InitializationWrites n es) {j : Nat}
    {e : Event (Thread n) Unit Nat} (lookup : (outputTrace es)[j]? = some e)
    (kind : e.kind = .write) : e.value = j + 1 := by
  by_cases before : j < es.length
  · have bound : j / 2 < n := by rw [writes.length] at before; omega
    let i : Fin n := ⟨j / 2, bound⟩
    by_cases first : j = 2 * i.val
    · rw [first, firstAt writes i] at lookup
      cases lookup
      simp [first, firstWrite, firstValue]
    · have second : j = 2 * i.val + 1 := by dsimp [i] at first ⊢; omega
      rw [second, secondAt writes i] at lookup
      cases lookup
      simp [second, secondWrite, secondValue]
  · by_cases nil : j = es.length
    · have atNil : (outputTrace es)[es.length]? = some (nilWrite n) := by
        unfold outputTrace
        rw [List.getElem?_append_left (by simp), List.getElem?_concat_length]
      rw [nil, atNil] at lookup
      cases lookup
      simp [nil, writes.length, nilWrite, nilValue]
    · have after : (es ++ [nilWrite n]).length ≤ j := by
        simp only [List.length_append, List.length_singleton]
        omega
      unfold outputTrace at lookup
      rw [List.getElem?_append_right after] at lookup
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_getElem? lookup)
      cases kind

/-- With all successor reads, each thread's second write has a coherence
edge to the next thread's first write. The program-order edges between
each thread's two writes complete the cycle. -/
theorem successor_output_cycle (nonempty : 0 < n) (writes : InitializationWrites n es)
    {rf : Rel} (valid : ReadsFrom (outputTrace es) rf) :
    ¬ (traceGraph (outputTrace es) rf).RA := by
  have differentiated : Differentiated (outputTrace es) := by
    intro i j w w' first second wk wk' _ equalValues
    have value := outputTrace_writeValue writes first wk
    have value' := outputTrace_writeValue writes second wk'
    omega
  let graph := traceGraph (outputTrace es) rf
  let edges := join (join graph.po graph.rf) (graph.co ())
  have po (i : Fin n) : edges (2 * i.val) (2 * i.val + 1) :=
    .inl (.inl ⟨by omega, firstWrite i, firstAt writes i, secondWrite i, secondAt writes i, rfl⟩)
  have co (i : Fin n) : edges (2 * i.val + 1) (2 * (next i).val) := by
    have source : rf (2 * (next i).val) (2 * n + 1 + i.val) :=
      valid.edge_of_match differentiated (firstAt writes (next i)) (readAt writes i) rfl rfl rfl rfl
    have order : graph.po (2 * i.val + 1) (2 * n + 1 + i.val) :=
      ⟨by have := i.isLt; omega, secondWrite i, secondAt writes i, successorRead i, readAt writes i, rfl⟩
    exact .inr ((traceGraph_co_iff valid).mpr
      ⟨⟨secondWrite i, secondAt writes i, rfl, rfl⟩,
       ⟨firstWrite (next i), firstAt writes (next i), rfl, rfl⟩,
       by omega, _, .edge (.inl order), source⟩)
  have chain (k : Nat) (bound : k < n) : Reach edges 0 (2 * k + 1) := by
    induction k with
    | zero => exact .edge (po ⟨0, nonempty⟩)
    | succ k ih =>
      have prior : k < n := by omega
      let i : Fin n := ⟨k, prior⟩
      have step := co i
      have nextValue : (next i).val = k + 1 := by simp [next, i, bound]
      rw [nextValue] at step
      exact .tail (.tail (ih prior) step) (po ⟨k + 1, bound⟩)
  let last : Fin n := ⟨n - 1, by omega⟩
  have close := co last
  have nextValue : (next last).val = 0 := by simp [next, last, Nat.sub_add_cancel nonempty]
  rw [nextValue] at close
  exact fun consistent ↦ consistent () 0 (.tail (chain (n-1) last.isLt) close)

theorem commonWord_violates_RA {Alphabet : Type} (D : Fin n → DFA Alphabet) (nonempty : 0 < n)
    (common : ∃ word, ∀ i, (D i).Accepts word) : ¬ (dfarm D).ModelsRA (0 : Nat) := by
  intro safe
  obtain ⟨init, shift, out, initPath, shiftPath, outPath, es, writes, trace⟩ :=
    commonWord_has_output_run D nonempty common
  obtain ⟨rf, valid, consistent⟩ := safe ((initPath.append shiftPath).append outPath)
  rw [trace] at valid consistent
  exact successor_output_cycle nonempty writes valid consistent

theorem commonWord_violates_SRA {Alphabet : Type} (D : Fin n → DFA Alphabet) (nonempty : 0 < n)
    (common : ∃ word, ∀ i, (D i).Accepts word) : ¬ (dfarm D).ModelsSRA (0 : Nat) := by
  intro sra
  apply commonWord_violates_RA D nonempty common
  intro q xs path
  obtain ⟨rf, valid, consistent⟩ := sra path
  exact ⟨rf, valid, consistent.toRA⟩

end RA.PSPACE
