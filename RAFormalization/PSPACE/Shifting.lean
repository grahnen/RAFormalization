import RAFormalization.PSPACE.DFAReduction

/-! Synchronizing one DFA transition per thread in a shifting round. -/

namespace RA.PSPACE

variable {Alphabet A : Type} {n : Nat} {D : Fin n → DFA Alphabet}

def blockInputs (D : Fin n → DFA Alphabet) (b : Block D) (value : A) : List (In D A) :=
  ((program D).ops b).map fun op ↦ (op, value)

@[simp] theorem blockInputs_ops (D : Fin n → DFA Alphabet) (b : Block D) (value : A) :
    (blockInputs D b value).map Prod.fst = (program D).ops b := by
  simp [blockInputs, List.map_map, Function.comp_def]

theorem block_nonempty (D : Fin n → DFA Alphabet) (b : Block D) :
    0 < ((program D).ops b).length := by
  cases b <;> simp [program]

theorem block_path (D : Fin n → DFA Alphabet) (b : Block D) (value : A) :
    Path (dfarm D) (.ready ((program D).source b)) (blockInputs D b value)
      (.ready ((program D).target b)) :=
  (program D).block_path b (blockInputs_ops D b value) (block_nonempty D b)

theorem replay_single {op : Action D} {xs : List (In D A)}
    (ops : xs.map Prod.fst = [op]) (mem : Store D A) :
    ∃ value, xs = [(op, value)] ∧ replay mem xs = execute mem (op, value) := by
  obtain ⟨step, tail, rfl, label, empty⟩ := List.map_eq_cons_iff.mp ops
  rcases step with ⟨stepOp, value⟩
  change stepOp = op at label
  subst stepOp
  have emptyTail := List.map_eq_nil_iff.mp empty
  exact ⟨value, by simp [emptyTail], by simp [emptyTail, replay]⟩

theorem epsilon_store {xs : List (In D A)} (mem : Store D A)
    (ops : xs.map Prod.fst = [Op.copy .nul .nul]) : replay mem xs = mem := by
  obtain ⟨_, _, replayEq⟩ := replay_single ops mem
  rw [replayEq]
  funext reg
  by_cases equality : reg = Register.nul <;> simp [execute, update, equality]

theorem epsilon_events {xs : List (In D A)} (mem : Store D A)
    (ops : xs.map Prod.fst = [Op.copy .nul .nul]) : events mem xs = [] := by
  obtain ⟨_, rfl, _⟩ := replay_single ops mem
  rfl

/-- At the boundary before DFA k, only DFAs with smaller indices have
already consumed the letter of the current round. -/
def roundWord (word : List (Option Alphabet)) (a : Option Alphabet) (k : Nat) (i : Fin n) :=
  if i.val < k then word ++ [a] else word

theorem roundWord_same (word : List (Option Alphabet)) (a : Option Alphabet)
    {i j : Fin n} (different : j ≠ i) :
    roundWord word a (i.val + 1) j = roundWord word a i.val j := by
  have unequal : j.val ≠ i.val := fun eq ↦ different (Fin.ext eq)
  have sameTest : j.val < i.val + 1 ↔ j.val < i.val := by omega
  simp [roundWord, sameTest]

def TokenAtState (D : Fin n → DFA Alphabet) (token : Fin n → A)
    (words : Fin n → List (Option Alphabet)) (mem : Store D A) : Prop :=
  ∀ i, mem (.dfa i (run (D i) (words i))) = token i

def TokenDeterminesState (D : Fin n → DFA Alphabet) (token : Fin n → A)
    (words : Fin n → List (Option Alphabet)) (mem : Store D A) : Prop :=
  ∀ i q, mem (.dfa i q) = token i → q = run (D i) (words i)

theorem nextState (word : List (Option Alphabet)) (a : Option Alphabet) (i : Fin n) :
    run (D i) (roundWord word a (i.val + 1) i) = transition (D i) (run (D i) word) a := by
  simp [roundWord, run_snoc]

/-- If the chosen register holds the thread's token, the block moves it
to the DFA's actual successor state. -/
theorem follow_letter {token : Fin n → A} {mem : Store D A}
    {word : List (Option Alphabet)} {a : Option Alphabet} {i : Fin n}
    (tokens : TokenAtState D token (roundWord word a i.val) mem)
    {xs : List (In D A)}
    (ops : xs.map Prod.fst = (program D).ops (.shift a i (run (D i) word))) :
    TokenAtState D token (roundWord word a (i.val + 1)) (replay mem xs) := by
  have effect := shift_effect mem a i (run (D i) word) xs ops
  intro j
  by_cases same : j = i
  · subst j
    rw [nextState, effect.2.2.1, if_pos rfl]
    simpa [roundWord] using tokens i
  · rw [roundWord_same word a same, effect.2.2.2 j same]
    exact tokens j

/-- After an arbitrary guess, any surviving token still identifies the
genuine DFA successor for the current letter. -/
theorem track_letter {token : Fin n → A} {mem : Store D A}
    {word : List (Option Alphabet)} {a : Option Alphabet} {i : Fin n} {q : DState (D i)}
    (different : mem .nul ≠ token i)
    (tokens : TokenDeterminesState D token (roundWord word a i.val) mem)
    {xs : List (In D A)}
    (ops : xs.map Prod.fst = (program D).ops (.shift a i q)) :
    TokenDeterminesState D token (roundWord word a (i.val + 1)) (replay mem xs) := by
  have effect := shift_effect mem a i q xs ops
  intro j p atRegister
  by_cases same : j = i
  · subst j
    rw [effect.2.2.1] at atRegister
    split at atRegister
    · rename_i destination
      have chosen : q = run (D i) word := by
        simpa [roundWord] using tokens i q atRegister
      rw [nextState, ← chosen]
      exact destination
    · exact False.elim (different atRegister)
  · rw [roundWord_same word a same]
    rw [effect.2.2.2 j same] at atRegister
    exact tokens j p atRegister

private theorem complete_round {token : Fin n → A} {mem : Store D A}
    (word : List (Option Alphabet)) (a : Option Alphabet)
    (tokens : TokenAtState D token (fun _ ↦ word) mem) :
    ∃ xs : List (In D A), Path (dfarm D) (.ready .main) xs (.ready .main) ∧
      TokenAtState D token (fun _ ↦ word ++ [a]) (replay mem xs) ∧ events mem xs = [] := by
  have advance (k : Nat) (bound : k ≤ n) :
      ∃ xs : List (In D A), Path (dfarm D) (.ready .main) xs (.ready (.shift a k)) ∧
        TokenAtState D token (roundWord word a k) (replay mem xs) ∧ events mem xs = [] := by
    induction k with
    | zero =>
      let choose := blockInputs D (.choose a) (mem .nul)
      let enter := blockInputs D (.firstDFA a) (mem .nul)
      refine ⟨choose ++ enter, (block_path D (.choose a) _).append (block_path D (.firstDFA a) _), ?_, ?_⟩
      · rw [replay_append, epsilon_store mem (blockInputs_ops D (.choose a) _),
          epsilon_store mem (blockInputs_ops D (.firstDFA a) _)]
        simpa [roundWord] using tokens
      · rw [events_append, epsilon_events mem (blockInputs_ops D (.choose a) _),
          epsilon_events _ (blockInputs_ops D (.firstDFA a) _), List.nil_append]
    | succ k ih =>
      obtain ⟨xs, path, atCut, quiet⟩ := ih (by omega)
      let i : Fin n := ⟨k, by omega⟩
      let block : Block D := .shift a i (run (D i) word)
      let tail := blockInputs D block (mem .nul)
      refine ⟨xs ++ tail, path.append (block_path D block _), ?_, ?_⟩
      · rw [replay_append]
        exact follow_letter (i := i) atCut (blockInputs_ops D block _)
      · rw [events_append, quiet, (shift_effect _ a i _ tail (blockInputs_ops D block _)).1]
        rfl
  obtain ⟨xs, path, finalTokens, quiet⟩ := advance n (Nat.le_refl _)
  refine ⟨xs ++ blockInputs D (.finish a) (mem .nul), path.append (block_path D (.finish a) _), ?_, ?_⟩
  · rw [replay_append, epsilon_store _ (blockInputs_ops D (.finish a) _)]
    intro i
    simpa [roundWord, i.isLt] using finalTokens i
  · rw [events_append, quiet, epsilon_events _ (blockInputs_ops D (.finish a) _), List.nil_append]

/-- The synchronized machine can follow the DFA computation of any word. -/
theorem execute_word {token : Fin n → A} {mem : Store D A}
    (word : List (Option Alphabet)) (initial : TokenAtState D token (fun _ ↦ []) mem) :
    ∃ xs : List (In D A), Path (dfarm D) (.ready .main) xs (.ready (.output 0)) ∧
      TokenAtState D token (fun _ ↦ word) (replay mem xs) ∧ events mem xs = [] := by
  let AtMain (pre : List (Option Alphabet)) :=
    ∃ xs : List (In D A), Path (dfarm D) (.ready .main) xs (.ready .main) ∧
      TokenAtState D token (fun _ ↦ pre) (replay mem xs) ∧ events mem xs = []
  have follow (rest : List (Option Alphabet)) : ∀ pre, AtMain pre → AtMain (pre ++ rest) := by
    induction rest with
    | nil => simp
    | cons a rest ih =>
      intro pre before
      obtain ⟨xs, path, tokens, quiet⟩ := before
      obtain ⟨round, shiftPath, shifted, roundQuiet⟩ := complete_round pre a tokens
      have after : AtMain (pre ++ [a]) := by
        refine ⟨xs ++ round, path.append shiftPath, ?_, ?_⟩
        · rwa [replay_append]
        · rw [events_append, quiet, roundQuiet, List.nil_append]
      simpa [List.append_assoc] using ih (pre ++ [a]) after
  obtain ⟨xs, path, tokens, quiet⟩ := follow word [] ⟨[], .nil _, initial, rfl⟩
  refine ⟨xs ++ blockInputs D .beginOutput (mem .nul), path.append (block_path D .beginOutput _), ?_, ?_⟩
  · rw [replay_append, epsilon_store _ (blockInputs_ops D .beginOutput _)]
    simpa using tokens
  · rw [events_append, quiet, epsilon_events _ (blockInputs_ops D .beginOutput _), List.nil_append]

private def ShiftInvariant (token : Fin n → A) (nilValue : A)
    (phase : Phase Alphabet) (mem : Store D A) : Prop :=
  mem .nul = nilValue ∧
  match phase with
  | .main | .output _ =>
    ∃ word, TokenDeterminesState D token (fun _ ↦ word) mem
  | .letter a =>
    ∃ word, TokenDeterminesState D token (roundWord word a 0) mem
  | .shift a k =>
    ∃ word, TokenDeterminesState D token (roundWord word a k) mem
  | .init _ | .afterInit => False

/-- Any path from the start of shifting to output has a common word. A
token in a final register witnesses acceptance by that automaton. -/
theorem output_tokens_have_word {token : Fin n → A} {mem : Store D A}
    (nilDifferent : ∀ i, mem .nul ≠ token i)
    (initial : TokenDeterminesState D token (fun _ ↦ []) mem)
    {xs : List (In D A)}
    (path : Path (dfarm D) (.ready .main) xs (.ready (.output 0))) :
    ∃ word, ∀ i, replay mem xs (.dfa i final) = token i → run (D i) word = final := by
  let invariant (phase : Phase Alphabet) (store : Store D A) (_ : List (Event (Thread n) Unit A)) :=
    ShiftInvariant token (mem .nul) phase store
  have full : ∀ b store es (steps : List (In D A)),
      invariant ((program D).source b) store es →
      steps.map Prod.fst = (program D).ops b →
      invariant ((program D).target b) (replay store steps) (es ++ events store steps) := by
    intro b store es steps valid ops
    change ShiftInvariant token (mem .nul) _ _ at valid ⊢
    cases b with
    | init | writeNil | begin => exact False.elim valid.2
    | choose a =>
      rw [epsilon_store store ops]
      obtain ⟨nilEq, word, tracks⟩ := valid
      exact ⟨nilEq, word, by simpa [roundWord] using tracks⟩
    | firstDFA a =>
      rwa [epsilon_store store ops]
    | shift a i q =>
      obtain ⟨nilEq, word, tracks⟩ := valid
      refine ⟨(shift_effect store a i q steps ops).2.1.trans nilEq, word, ?_⟩
      exact track_letter (nilEq ▸ nilDifferent i) tracks ops
    | finish a =>
      rw [epsilon_store store ops]
      obtain ⟨nilEq, word, tracks⟩ := valid
      exact ⟨nilEq, word ++ [a], fun i q eq ↦ by
        simpa [roundWord, i.isLt] using tracks i q eq⟩
    | beginOutput => rwa [epsilon_store store ops]
    | output i =>
      obtain ⟨v, _, read⟩ := replay_single ops store
      rw [read]
      exact valid
  have atOutput := (program D).ready_invariant invariant full path mem ⟨rfl, [], initial⟩
  obtain ⟨_, word, tracks⟩ := atOutput
  exact ⟨word, fun i hasToken ↦ (tracks i final hasToken).symm⟩

/-- The store at the start of output can contain all successor-thread
tokens in the final registers exactly for a common accepted word. -/
theorem commonWord_iff_final_tokens {token : Fin n → A} {mem : Store D A} (nonempty : 0 < n)
    (nilDifferent : ∀ i, mem .nul ≠ token i)
    (initial : ∀ i q, mem (.dfa i q) = token i ↔ q = start (D i)) :
    (∃ word, ∀ i, (D i).Accepts word) ↔
      ∃ xs : List (In D A), Path (dfarm D) (.ready .main) xs (.ready (.output 0)) ∧
        ∀ i, replay mem xs (.dfa i final) = token i := by
  rw [← normalized_intersection D nonempty]
  constructor
  · rintro ⟨word, accepted⟩
    obtain ⟨xs, path, tokens, _⟩ := execute_word word (fun i ↦ (initial i _).mpr rfl)
    exact ⟨xs, path, fun i ↦ accepted i ▸ tokens i⟩
  · rintro ⟨xs, path, tokens⟩
    obtain ⟨word, accepts⟩ :=
      output_tokens_have_word nilDifferent (fun i q ↦ (initial i q).mp) path
    exact ⟨word, fun i ↦ accepts i (tokens i)⟩

end RA.PSPACE
