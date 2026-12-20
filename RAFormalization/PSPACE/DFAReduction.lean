import RAFormalization.PSPACE.DFA
import RAFormalization.PSPACE.Paths

/-! The initialization, shifting, and output phases of Section 4.1. -/

namespace RA.PSPACE

abbrev Thread (n : Nat) := Option (Fin n)

def previous (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> have := i.isLt <;> omega⟩

def next (i : Fin n) : Fin n :=
  ⟨if i.val + 1 < n then i.val + 1 else 0, by split <;> have := i.isLt <;> omega⟩

@[simp] theorem previous_next (i : Fin n) : previous (next i) = i := by
  apply Fin.ext
  simp [next, previous]
  split <;> (try split) <;> have := i.isLt <;> omega

@[simp] theorem next_previous (i : Fin n) : next (previous i) = i := by
  apply Fin.ext
  simp [next, previous]
  split <;> (try split) <;> have := i.isLt <;> omega

inductive Register (D : Fin n → DFA Alphabet) where
  | nul
  | dfa (i : Fin n) (q : DState (D i))

private theorem dfa_eq {D : Fin n → DFA Alphabet} {i : Fin n} {p q : DState (D i)} :
    Register.dfa i p = (Register.dfa i q : Register D) ↔ p = q := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    rfl

instance {D : Fin n → DFA Alphabet} : DecidableEq (Register D)
  | .nul, .nul => isTrue rfl
  | .nul, .dfa _ _ | .dfa _ _, .nul => isFalse (by intro h; cases h)
  | .dfa i p, .dfa j q =>
    if eq : i = j then by
      subst j
      exact if same : p = q then isTrue (dfa_eq.mpr same) else isFalse (fun h => same (dfa_eq.mp h))
    else isFalse (by intro h; cases h; exact eq rfl)

inductive Phase (Alphabet : Type) where
  | init (i : Nat)
  | afterInit
  | main
  | letter (a : Option Alphabet)
  | shift (a : Option Alphabet) (i : Nat)
  | output (i : Nat)

inductive Block (D : Fin n → DFA Alphabet) where
  | init (i : Fin n)
  | writeNil
  | begin
  | choose (a : Option Alphabet)
  | firstDFA (a : Option Alphabet)
  | shift (a : Option Alphabet) (i : Fin n) (q : DState (D i))
  | finish (a : Option Alphabet)
  | beginOutput
  | output (i : Fin n)

abbrev Action (D : Fin n → DFA Alphabet) := Op (Thread n) Unit (Register D)
abbrev In (D : Fin n → DFA Alphabet) (A : Type) := Input (Thread n) Unit (Register D) A
abbrev Store (D : Fin n → DFA Alphabet) (A : Type) := Register D → A

/-- Remark 2.2 realizes an epsilon edge by copying a register to itself. -/
private abbrev silent : Action D := .copy .nul .nul

private def clears (rs : List (Register D)) : List (Action D) :=
  rs.map fun r ↦ .copy r .nul

private def shiftRegs (D : Fin n → DFA Alphabet) (i : Fin n) (dst : DState (D i)) : List (Register D) :=
  (((D i).states).filter (fun q => decide (q ≠ dst))).map (Register.dfa i)

private theorem shiftRegs_local (h : r ∈ shiftRegs D i dst) :
    ∃ q, q ≠ dst ∧ r = Register.dfa i q := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact ⟨q, by simpa using (List.mem_filter.mp hq).2, rfl⟩

private theorem mem_shiftRegs {D : Fin n → DFA Alphabet} {i : Fin n} {p dst : DState (D i)} :
    Register.dfa i p ∈ shiftRegs D i dst ↔ p ≠ dst := by
  constructor
  · intro h
    obtain ⟨q,hq,eq⟩ := shiftRegs_local h
    exact (dfa_eq.mp eq).symm ▸ hq
  · intro h
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨DFA.mem_states p, by simpa⟩)

/-- The state `shift a n` is the paper's return state for the round on a. -/
def program (D : Fin n → DFA Alphabet) : Program (Phase Alphabet) (Block D) (Thread n) (Register D) where
  initial := .init 0
  source
    | .init i => .init i
    | .writeNil => .init n
    | .begin => .afterInit
    | .choose _ | .beginOutput => .main
    | .firstDFA a => .letter a
    | .shift a i _ => .shift a i
    | .finish a => .shift a n
    | .output i => .output i
  target
    | .init i => .init (i.val + 1)
    | .writeNil => .afterInit
    | .begin | .finish _ => .main
    | .choose a => .letter a
    | .firstDFA a => .shift a 0
    | .shift a i _ => .shift a (i.val + 1)
    | .beginOutput => .output 0
    | .output i => .output (i.val + 1)
  ops
    | .init i =>
      [.write (some i) () (.dfa (previous i) (start (D (previous i)))),
       .write (some i) () (.dfa i final)]
    | .writeNil => [.write none () .nul]
    | .begin | .choose _ | .firstDFA _ | .finish _ | .beginOutput => [silent]
    | .shift a i q =>
      let dst := transition (D i) q a
      .copy (.dfa i dst) (.dfa i q) :: (clears (shiftRegs D i dst) ++ [silent])
    | .output i => [.read (some i) () (.dfa i final)]

def dfarm (D : Fin n → DFA Alphabet) := (program D).machine

variable {Alphabet A : Type} {n : Nat} {D : Fin n → DFA Alphabet}

private theorem clear_effect (mem : Store D A) (rs : List (Register D)) (xs : List (In D A))
    (ops : xs.map Prod.fst = clears rs) :
    events mem xs = [] ∧ ∀ r : Register D, replay mem xs r = if r ∈ rs then mem .nul else mem r := by
  induction rs generalizing mem xs with
  | nil =>
    have : xs = [] := List.map_eq_nil_iff.mp ops
    subst xs
    simp [events, replay]
  | cons dst rs ih =>
    cases xs with
    | nil => simp [clears] at ops
    | cons x xs =>
      obtain ⟨op,v⟩ := x
      simp only [clears, List.map_cons, List.cons.injEq] at ops
      obtain ⟨rfl, tail⟩ := ops
      have next := ih (update mem dst (mem .nul)) xs tail
      refine ⟨next.1, fun r => ?_⟩
      change replay (update mem dst (mem .nul)) xs r = _
      rw [next.2]
      have nilValue : update mem dst (mem .nul) .nul = mem .nul := by
        by_cases same : Register.nul = dst <;> simp [update, same]
      rw [nilValue]
      by_cases eq : r = dst <;> by_cases h : r ∈ rs <;> simp [update, eq, h]

/-- A shifting block changes only its own DFA registers. The chosen value
goes into the successor register and all other registers receive nil. -/
theorem shift_effect (mem : Store D A) (a : Option Alphabet) (i : Fin n) (q : DState (D i))
    (xs : List (In D A)) (ops : xs.map Prod.fst = (program D).ops (.shift a i q)) :
    let dst := transition (D i) q a
    events mem xs = [] ∧ replay mem xs .nul = mem .nul ∧
      (∀ p, replay mem xs (.dfa i p) = if p = dst then mem (.dfa i q) else mem .nul) ∧
      ∀ j : Fin n, j ≠ i → ∀ p, replay mem xs (.dfa j p) = mem (.dfa j p) := by
  cases xs with
  | nil => simp [program] at ops
  | cons x xs =>
    obtain ⟨op,v⟩ := x
    simp only [program, List.map_cons, List.cons.injEq] at ops
    obtain ⟨rfl, tail⟩ := ops
    let dst := transition (D i) q a
    let changed := update mem (.dfa i dst) (mem (.dfa i q))
    have tail' : xs.map Prod.fst = clears (shiftRegs D i dst ++ [.nul]) := by
      simpa [clears, silent, dst] using tail
    have clear := clear_effect changed _ xs tail'
    change events changed xs = [] ∧ replay changed xs .nul = mem .nul ∧
      (∀ p, replay changed xs (.dfa i p) = if p = dst then mem (.dfa i q) else mem .nul) ∧
      (∀ j : Fin n, j ≠ i → ∀ p, replay changed xs (.dfa j p) = mem (.dfa j p))
    refine ⟨clear.1, ?_, ?_, ?_⟩
    · simp [clear.2, changed, update]
    · intro p
      by_cases eq : p = dst <;> simp [clear.2, mem_shiftRegs, changed, update, eq]
    · intro j ne p
      have notMem : Register.dfa j p ∉ shiftRegs D i dst := by
        intro h
        obtain ⟨r,_,eq⟩ := shiftRegs_local h
        cases eq
        exact ne rfl
      have notDst : Register.dfa j p ≠ (.dfa i dst : Register D) := by
        intro eq
        cases eq
        exact ne rfl
      simp [clear.2, notMem, changed, update, notDst]

end RA.PSPACE
