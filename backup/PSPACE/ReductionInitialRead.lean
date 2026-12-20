import RAFormalization

namespace RA.PSPACE.ReductionInitialRead

private def automaton : DFA Unit where
  size := 2
  initial := 0
  step := fun _ _ ↦ 0
  accept := fun q ↦ decide (q.val = 1)

private def family : Fin 1 → DFA Unit := fun _ ↦ automaton
private abbrev i : Fin 1 := 0

theorem empty_intersection : ¬ ∃ word, ∀ j, (family j).Accepts word := by
  have stays (xs : List Unit) : xs.foldl automaton.step automaton.initial = automaton.initial := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  rintro ⟨word, accepts⟩
  have h := accepts i
  change automaton.accept (word.foldl automaton.step automaton.initial) = true at h
  rw [stays word] at h
  cases h

private def initPair : List (In family Nat) :=
  [(.write (some i) () (.dfa i (start (family i))), 1),
   (.write (some i) () (.dfa i final), 2)]

private def guess : Block family := .shift none i (.inl ⟨1, by change 1 < 2; decide⟩)

private def inputs : List (In family Nat) :=
  initPair ++ blockInputs family .writeNil 3 ++ blockInputs family .begin 0 ++
    blockInputs family (.choose none) 0 ++ blockInputs family (.firstDFA none) 0 ++
    blockInputs family guess 0 ++ blockInputs family (.finish none) 0 ++
    blockInputs family .beginOutput 0 ++ blockInputs family (.output i) 0

private theorem path : Path (dfarm family) (dfarm family).initial inputs (.ready (.output 1)) := by
  have p := (program family).block_path (.init i) (xs := initPair) rfl
    (block_nonempty family (.init i))
  have p := p.append (block_path family .writeNil (3 : Nat))
  have p := p.append (block_path family .begin (0 : Nat))
  have p := p.append (block_path family (.choose none) (0 : Nat))
  have p := p.append (block_path family (.firstDFA none) (0 : Nat))
  have p := p.append (block_path family guess (0 : Nat))
  have p := p.append (block_path family (.finish none) (0 : Nat))
  have p := p.append (block_path family .beginOutput (0 : Nat))
  exact p.append (block_path family (.output i) (0 : Nat))

private def read : Event (Thread 1) Unit Nat := ⟨.read, some i, (), 0⟩

private theorem events_eq : events (fun _ ↦ 0) inputs =
    [firstWrite i, secondWrite i, ⟨.write, none, (), 3⟩, read] := rfl

theorem violates_RA : ¬ (dfarm family).ModelsRA (0 : Nat) := by
  intro safe
  obtain ⟨rf, valid, _⟩ := safe path
  rw [events_eq] at valid
  obtain ⟨j, source, _⟩ := valid.2 3 read rfl rfl
  obtain ⟨earlier, w, present, r, readAt, _, _, _, value⟩ := valid.1 j 3 source
  have eq : r = read := Option.some.inj (Option.mem_def.mp readAt).symm
  subst r
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    simp at present <;> subst w <;> cases value

end RA.PSPACE.ReductionInitialRead
