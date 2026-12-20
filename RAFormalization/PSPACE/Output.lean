import RAFormalization.PSPACE.Initialization
import RAFormalization.PSPACE.Coherence

/-! The output phase reads each DFA's final register in thread order. -/

namespace RA.PSPACE

variable {Alphabet A : Type} {n : Nat} {D : Fin n → DFA Alphabet}

def outputEvent (mem : Store D A) (i : Fin n) : Event (Thread n) Unit A :=
  ⟨.read, some i, (), mem (.dfa i final)⟩

def successorRead (i : Fin n) : Event (Thread n) Unit Nat :=
  ⟨.read, some i, (), firstValue (next i)⟩

theorem execute_output_prefix (mem : Store D A) (k : Nat) (bound : k ≤ n) :
    ∃ xs : List (In D A),
      Path (dfarm D) (.ready (.output 0)) xs (.ready (.output k)) ∧
      replay mem xs = mem ∧ (events mem xs).length = k ∧
      ∀ i : Fin n, i.val < k → (events mem xs)[i.val]? = some (outputEvent mem i) := by
  induction k with
  | zero => exact ⟨[], .nil _, rfl, rfl, fun i order ↦ False.elim (Nat.not_lt_zero i.val order)⟩
  | succ k ih =>
    obtain ⟨pre, path, store, length, observe⟩ := ih (by omega)
    let i : Fin n := ⟨k, by omega⟩
    let read := blockInputs D (.output i) (mem .nul)
    have readStore : replay mem read = mem := rfl
    have readEvent : events mem read = [outputEvent mem i] := rfl
    refine ⟨pre ++ read, path.append (block_path D (.output i) _), ?_, ?_, ?_⟩
    · rw [replay_append, store, readStore]
    · rw [events_append, store, readEvent, List.length_append, length]
      rfl
    · intro j order
      rw [events_append, store, readEvent]
      by_cases earlier : j.val < k
      · rw [List.getElem?_append_left (by rw [length]; exact earlier)]
        exact observe j earlier
      · have idx : j.val = k := by omega
        have same : j = i := Fin.ext idx
        rw [same, show i.val = (events mem pre).length from length.symm,
          List.getElem?_concat_length]

/-- Every common word yields an initialized path that takes all output
transitions, reading the first-write value of the next thread at each. -/
theorem commonWord_has_output_run (D : Fin n → DFA Alphabet) (nonempty : 0 < n)
    (common : ∃ word, ∀ i, (D i).Accepts word) :
    ∃ (init shift out : List (In D Nat)),
      Path (dfarm D) (dfarm D).initial init (.ready .main) ∧
      Path (dfarm D) (.ready .main) shift (.ready (.output 0)) ∧
      Path (dfarm D) (.ready (.output 0)) out (.ready (.output n)) ∧
      ∃ es, InitializationWrites n es ∧
        events (fun _ ↦ 0) (init ++ shift ++ out) =
          (es ++ [⟨.write, none, (), nilValue n⟩]) ++ List.ofFn successorRead := by
  obtain ⟨word, accepted⟩ := (normalized_intersection D nonempty).mpr common
  obtain ⟨init, initPath, initStore, es, writes, initLog⟩ := execute_initialization D
  obtain ⟨shift, shiftPath, tokens, silent⟩ := execute_word word
    (mem := initializedStore D) (token := fun i ↦ firstValue (next i))
    (fun i ↦ (initialized_token i _).mpr rfl)
  let mem := replay (initializedStore D) shift
  have finalToken (i : Fin n) : mem (.dfa i final) = firstValue (next i) :=
    accepted i ▸ tokens i
  obtain ⟨out, outputPath, _, length, observed⟩ := execute_output_prefix mem n (Nat.le_refl _)
  refine ⟨init, shift, out, initPath, shiftPath, outputPath, es, writes, ?_⟩
  rw [events_append, replay_append, initStore, events_append, initStore, silent, List.append_nil, initLog]
  congr 1
  apply List.ext_getElem
  · simpa using length
  · intro j hj hj'
    let i : Fin n := ⟨j, by simpa using hj'⟩
    have value := observed i i.isLt
    change (events mem out)[j]? = some (outputEvent mem i) at value
    rw [List.getElem?_eq_getElem hj] at value
    have read : (events mem out)[j] = outputEvent mem i := Option.some.inj value
    rw [read, List.getElem_ofFn]
    simp [outputEvent, successorRead, finalToken i, i]

/-- In the output trace each read selects the first write of the next
thread. The nil write occupies the position just before the reads. -/
theorem successor_readsFrom {es : List (Event (Thread n) Unit Nat)}
    (writes : InitializationWrites n es) :
    let beforeReads := es ++ [⟨.write, none, (), nilValue n⟩]
    let trace := beforeReads ++ List.ofFn successorRead
    ReadsFrom trace (fun w r ↦ ∃ i : Fin n, w = 2 * (next i).val ∧ r = beforeReads.length + i.val) := by
  let pre := es ++ [⟨.write, none, (), nilValue n⟩]
  let trace := pre ++ List.ofFn successorRead
  have firstAt (i : Fin n) : trace[2 * i.val]? = some (firstWrite i) := by
    have order : 2 * i.val < es.length := by rw [writes.length]; have := i.isLt; omega
    change (pre ++ List.ofFn successorRead)[2 * i.val]? = _
    rw [List.getElem?_append_left (by simp [pre]; omega)]
    change (es ++ [⟨.write, none, (), nilValue n⟩])[2 * i.val]? = _
    rw [List.getElem?_append_left order]
    exact writes.first i i.isLt
  have readAt (i : Fin n) : trace[pre.length + i.val]? = some (successorRead i) := by
    change (pre ++ List.ofFn successorRead)[pre.length + i.val]? = _
    rw [List.getElem?_append_right (by omega)]
    simp [i.isLt]
  change ReadsFrom trace (fun w r ↦ ∃ i : Fin n, w = 2 * (next i).val ∧ r = pre.length + i.val)
  constructor
  · rintro w r ⟨i, rfl, rfl⟩
    have before : 2 * (next i).val < pre.length := by
      simp [pre, writes.length]
      have := (next i).isLt
      omega
    exact ⟨by omega, firstWrite (next i), firstAt _, successorRead i, readAt i, rfl, rfl, rfl, rfl⟩
  · intro j read atRead kind
    have outside : pre.length ≤ j := by
      by_cases before : j < pre.length
      · change (pre ++ List.ofFn successorRead)[j]? = _ at atRead
        rw [List.getElem?_append_left before] at atRead
        rcases List.mem_append.mp (List.mem_of_getElem? atRead) with old | nil
        · exact Kind.noConfusion (kind.symm.trans (writes.writes read old))
        · simp at nil
          subst read
          cases kind
      · exact Nat.le_of_not_gt before
    have bound : j - pre.length < n := by
      have present := (List.getElem?_eq_some_iff.mp atRead).1
      simpa [trace, List.length_append, Nat.sub_lt_iff_lt_add outside, Nat.add_comm] using present
    let i : Fin n := ⟨j - pre.length, bound⟩
    have idx : j = pre.length + i.val := by simp [i]; omega
    refine ⟨2 * (next i).val, ⟨i, rfl, idx⟩, ?_⟩
    rintro k ⟨l, rfl, same⟩
    have eq : l = i := Fin.ext (by omega)
    rw [eq]

/-- The common-word execution admits the reads-from edges from the first
write of each successor thread to the corresponding output. -/
theorem commonWord_has_output_graph (D : Fin n → DFA Alphabet) (nonempty : 0 < n)
    (common : ∃ word, ∀ i, (D i).Accepts word) :
    ∃ (xs : List (In D Nat)) (rf : Rel),
      Path (dfarm D) (dfarm D).initial xs (.ready (.output n)) ∧
      ReadsFrom (events (fun _ ↦ 0) xs) rf ∧
      ∀ i : Fin n, rf (2 * (next i).val) (2 * n + 1 + i.val) := by
  obtain ⟨init, shift, out, p₁, p₂, p₃, es, log, observed⟩ :=
    commonWord_has_output_run D nonempty common
  refine ⟨init ++ shift ++ out, fun w r ↦
    ∃ i : Fin n, w = 2 * (next i).val ∧ r = 2 * n + 1 + i.val,
    (p₁.append p₂).append p₃, ?_, ?_⟩
  · rw [observed]
    simpa [log.length] using successor_readsFrom log
  · intro i
    exact ⟨i, rfl, rfl⟩

end RA.PSPACE
