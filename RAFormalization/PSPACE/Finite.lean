import RAFormalization.PSPACE.Output

/-! The reduction uses finitely many reachable transition endpoints. -/

namespace RA.PSPACE

variable {Alphabet : Type} {n : Nat} {D : Fin n → DFA Alphabet}

private def registers (D : Fin n → DFA Alphabet) : List (Register D) :=
  .nul :: (List.finRange n).flatMap fun i ↦ (D i).states.map (Register.dfa i)

private theorem mem_registers (r : Register D) : r ∈ registers D := by
  cases r with
  | nul => simp [registers]
  | dfa i q =>
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨i, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_map_of_mem (DFA.mem_states q)⟩

private def letterBlocks (D : Fin n → DFA Alphabet) (a : Option Alphabet) : List (Block D) :=
  [.choose a, .firstDFA a, .finish a] ++
    (List.finRange n).flatMap fun i ↦ (D i).states.map (Block.shift a i)

private def blocks (D : Fin n → DFA Alphabet) (alphabet : List Alphabet) : List (Block D) :=
  [.writeNil, .begin, .beginOutput] ++
    (List.finRange n).map Block.init ++ (List.finRange n).map Block.output ++
    (none :: alphabet.map some).flatMap (letterBlocks D)

private theorem mem_blocks (alphabet : List Alphabet) (covers : ∀ a, a ∈ alphabet)
    (b : Block D) : b ∈ blocks D alphabet := by
  have normalized (a : Option Alphabet) : a ∈ none :: alphabet.map some := by
    cases a with
    | none => simp
    | some a => simp [covers a]
  have addLetter {a : Option Alphabet} {c : Block D} (h : c ∈ letterBlocks D a) :
      c ∈ blocks D alphabet := by
    unfold blocks
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨a, normalized a, h⟩
  cases b with
  | writeNil | begin | beginOutput => simp [blocks]
  | init i | output i =>
    have member : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i, rfl⟩
    simp [blocks, member]
  | choose a | firstDFA a | finish a => apply addLetter (a := a); simp [letterBlocks]
  | shift a i q =>
    apply addLetter (a := a)
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_map_of_mem (DFA.mem_states q)⟩

private def ReachablePhase (D : Fin n → DFA Alphabet) (q : Phase Alphabet) : Prop :=
  ∃ xs : List (In D Unit), Path (dfarm D) (dfarm D).initial xs (.ready q)

private theorem reach_block (b : Block D) (entry : ReachablePhase D ((program D).source b)) :
    ReachablePhase D ((program D).target b) := by
  obtain ⟨xs, path⟩ := entry
  exact ⟨xs ++ blockInputs D b (), path.append (block_path D b ())⟩

private theorem reach_init (k : Nat) (bound : k ≤ n) : ReachablePhase D (.init k) := by
  obtain ⟨xs, path, _⟩ := execute_init_prefix (D := D) k bound
  exact ⟨_, path.mapValues (fun _ ↦ ())⟩

private theorem reach_main : ReachablePhase D .main :=
  reach_block Block.begin (reach_block Block.writeNil (reach_init n (Nat.le_refl _)))

private theorem reach_shift (a : Option Alphabet) (k : Nat) (bound : k ≤ n) :
    ReachablePhase D (.shift a k) := by
  induction k with
  | zero => exact reach_block (.firstDFA a) (reach_block (.choose a) reach_main)
  | succ k ih =>
    let i : Fin n := ⟨k, by omega⟩
    exact reach_block (.shift a i (start (D i))) (ih (by omega))

private theorem reach_output (k : Nat) (bound : k ≤ n) : ReachablePhase D (.output k) := by
  induction k with
  | zero => exact reach_block .beginOutput reach_main
  | succ k ih => exact reach_block (.output ⟨k, by omega⟩) (ih (by omega))

/-- With a finite input alphabet the construction is a well-formed register
machine in the sense of Section 2.1. -/
theorem dfarm_wellFormed (D : Fin n → DFA Alphabet) (alphabet : List Alphabet)
    (covers : ∀ a, a ∈ alphabet) : (dfarm D).WellFormed := by
  apply (program D).machine_wellFormed (blocks D alphabet) (mem_blocks alphabet covers)
    (registers D) mem_registers
  intro b
  change ReachablePhase D ((program D).source b)
  cases b with
  | init i => exact reach_init i (Nat.le_of_lt i.isLt)
  | writeNil => exact reach_init n (Nat.le_refl _)
  | begin => exact reach_block Block.writeNil (reach_init n (Nat.le_refl _))
  | choose | beginOutput => exact reach_main
  | firstDFA a => exact reach_block (.choose a) reach_main
  | shift a i _ => exact reach_shift a i (Nat.le_of_lt i.isLt)
  | finish a => exact reach_shift a n (Nat.le_refl _)
  | output i => exact reach_output i (Nat.le_of_lt i.isLt)

end RA.PSPACE
