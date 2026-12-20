import RAFormalization.PSPACE.Shifting

/-! The two writes per DFA, the final nil write, and the initial token placement. -/

namespace RA.PSPACE

variable {Alphabet : Type} {n : Nat} {D : Fin n → DFA Alphabet}

def firstValue (i : Fin n) : Nat := 2 * i.val + 1
def secondValue (i : Fin n) : Nat := 2 * i.val + 2
def nilValue (n : Nat) : Nat := 2 * n + 1

/-- After k pairs of initialization writes, the untouched registers
still have the initial value zero. -/
def initPrefix (D : Fin n → DFA Alphabet) (k : Nat) : Store D Nat
  | .nul => 0
  | .dfa i q =>
    if q = start (D i) ∧ (next i).val < k then firstValue (next i)
    else if q = final ∧ i.val < k then secondValue i else 0

def initializedStore (D : Fin n → DFA Alphabet) : Store D Nat :=
  update (initPrefix D n) .nul (nilValue n)

def firstWrite (i : Fin n) : Event (Thread n) Unit Nat :=
  ⟨.write, some i, (), firstValue i⟩

def secondWrite (i : Fin n) : Event (Thread n) Unit Nat :=
  ⟨.write, some i, (), secondValue i⟩

structure InitializationWrites (k : Nat) (es : List (Event (Thread n) Unit Nat)) : Prop where
  length : es.length = 2 * k
  writes : ∀ e ∈ es, e.kind = .write
  first : ∀ i : Fin n, i.val < k → es[2 * i.val]? = some (firstWrite i)
  second : ∀ i : Fin n, i.val < k → es[2 * i.val + 1]? = some (secondWrite i)

private theorem InitializationWrites.append_pair {k : Nat} {es : List (Event (Thread n) Unit Nat)}
    (before : InitializationWrites k es) (i : Fin n) (atIndex : i.val = k) :
    InitializationWrites (k + 1) (es ++ [firstWrite i, secondWrite i]) := by
  refine ⟨by simp [before.length]; omega, ?_, ?_, ?_⟩
  · intro e member
    rcases List.mem_append.mp member with old | new
    · exact before.writes e old
    · simp [firstWrite, secondWrite] at new
      rcases new with rfl | rfl <;> rfl
  · intro j bound
    by_cases earlier : j.val < k
    · rw [List.getElem?_append_left (by rw [before.length]; omega)]
      exact before.first j earlier
    · have eq : j = i := Fin.ext (by omega)
      subst j
      rw [List.getElem?_append_right (by simp [before.length, atIndex])]
      simp [before.length, atIndex]
  · intro j bound
    by_cases earlier : j.val < k
    · rw [List.getElem?_append_left (by rw [before.length]; omega)]
      exact before.second j earlier
    · have eq : j = i := Fin.ext (by omega)
      subst j
      rw [List.getElem?_append_right (by rw [before.length, atIndex]; omega)]
      have index : 2 * i.val + 1 - es.length = 1 := by rw [before.length, atIndex]; omega
      simp [index]

theorem eq_start_reg (i j : Fin n) (q : DState (D j)) :
    Register.dfa j q = (Register.dfa (previous i) (start (D (previous i))) : Register D) ↔
      next j = i ∧ q = start (D j) := by
  constructor
  · intro equality
    cases equality
    exact ⟨next_previous _, rfl⟩
  · rintro ⟨same, rfl⟩
    have equality : previous i = j := by rw [← same, previous_next]
    subst j
    rfl

theorem eq_final_reg (i j : Fin n) (q : DState (D j)) :
    Register.dfa j q = (Register.dfa i final : Register D) ↔ j = i ∧ q = final := by
  constructor
  · intro equality
    cases equality
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem initPrefix_step (i : Fin n) :
    initPrefix D (i.val + 1) =
      update (update (initPrefix D i.val) (.dfa (previous i) (start (D (previous i))))
        (firstValue i)) (.dfa i final) (secondValue i) := by
  funext r
  cases r with
  | nul => simp [initPrefix, update]
  | dfa j q =>
    simp only [update, eq_final_reg, eq_start_reg, Fin.ext_iff]
    by_cases isStart : q = start (D j)
    · simp [initPrefix, isStart]
      split <;> (try split) <;> (try split) <;> simp_all [firstValue] <;> omega
    · by_cases isFinal : q = final
      · simp [initPrefix, isFinal]
        split <;> (try split) <;> (try split) <;> simp_all [secondValue] <;> omega
      · simp [initPrefix, isStart, isFinal]

theorem execute_init_prefix (k : Nat) (bound : k ≤ n) :
    ∃ xs : List (In D Nat), Path (dfarm D) (dfarm D).initial xs (.ready (.init k)) ∧
      replay (fun _ ↦ 0) xs = initPrefix D k ∧ InitializationWrites k (events (fun _ ↦ 0) xs) := by
  induction k with
  | zero =>
    refine ⟨[], .nil _, ?_, ⟨rfl, by simp [events], by simp, by simp⟩⟩
    funext r
    cases r <;> simp [replay, initPrefix]
  | succ k ih =>
    obtain ⟨pre, path, mem, log⟩ := ih (by omega)
    let i : Fin n := ⟨k, by omega⟩
    let tail : List (In D Nat) :=
      [(.write (some i) () (.dfa (previous i) (start (D (previous i)))), firstValue i),
       (.write (some i) () (.dfa i final), secondValue i)]
    have step := (program D).block_path (.init i) (xs := tail) rfl (block_nonempty D (.init i))
    refine ⟨pre ++ tail, path.append step, ?_, ?_⟩
    · rw [replay_append, mem]
      exact (initPrefix_step (D := D) i).symm
    · rw [events_append]
      exact log.append_pair i rfl

/-- The initialization phase reaches q_main with the two per-thread
tokens and one nil value placed in their designated registers. -/
theorem execute_initialization (D : Fin n → DFA Alphabet) :
    ∃ xs : List (In D Nat), Path (dfarm D) (dfarm D).initial xs (.ready .main) ∧
      replay (fun _ ↦ 0) xs = initializedStore D ∧
      ∃ es, InitializationWrites n es ∧
        events (fun _ ↦ 0) xs = es ++ [⟨.write, none, (), nilValue n⟩] := by
  obtain ⟨pre, path, store, writes⟩ := execute_init_prefix (D := D) n (Nat.le_refl _)
  let nilBlock := blockInputs D .writeNil (nilValue n)
  let enter := blockInputs D .begin 0
  refine ⟨(pre ++ nilBlock) ++ enter,
    (path.append (block_path D .writeNil _)).append (block_path D .begin _), ?_, ?_⟩
  · rw [replay_append, epsilon_store _ (blockInputs_ops D .begin _), replay_append, store]
    rfl
  · refine ⟨_, writes, ?_⟩
    rw [events_append, epsilon_events _ (blockInputs_ops D .begin _), List.append_nil, events_append]
    rfl

/-- The first write on the next thread places DFA i's token in i's start
register, and no other register of DFA i holds that token. -/
theorem initialized_token (i : Fin n) (q : DState (D i)) :
    initializedStore D (.dfa i q) = firstValue (next i) ↔ q = start (D i) := by
  by_cases isStart : q = start (D i)
  · simp [initializedStore, update, initPrefix, isStart, (next i).isLt]
  · have distinct : secondValue i ≠ firstValue (next i) := by
      unfold secondValue firstValue
      omega
    have nonzero : 0 ≠ firstValue (next i) := by simp [firstValue]
    by_cases isFinal : q = final <;>
      simp [initializedStore, update, initPrefix, isStart, isFinal, i.isLt, distinct, nonzero]

theorem initialized_nil (i : Fin n) : initializedStore D .nul ≠ firstValue (next i) := by
  have bound := (next i).isLt
  simp [initializedStore, update, nilValue, firstValue]
  omega

/-- After initialization, a path through shifting reaches the output
phase with every successor-thread token exactly when a common word exists. -/
theorem initialized_commonWord_iff_final_tokens (D : Fin n → DFA Alphabet) (nonempty : 0 < n) :
    (∃ word, ∀ i, (D i).Accepts word) ↔
      ∃ xs : List (In D Nat), Path (dfarm D) (.ready .main) xs (.ready (.output 0)) ∧
        ∀ i, replay (initializedStore D) xs (.dfa i final) = firstValue (next i) :=
  commonWord_iff_final_tokens nonempty initialized_nil initialized_token

end RA.PSPACE
