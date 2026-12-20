import Std

/-! Register-machine semantics from Figure 4 and value tracking for Sections 3 and 4. -/

namespace RA

inductive Op (Thread Var Reg : Type) where
  | write (thread : Thread) (var : Var) (dst : Reg)
  | read (thread : Thread) (var : Var) (src : Reg)
  | copy (dst src : Reg)

structure Machine (State Thread Var Reg : Type) where
  initial : State
  edge : State → Op Thread Var Reg → State → Prop

/-- A control path with a payload for each write. Read values are determined by replay. -/
abbrev Input (Thread Var Reg Value : Type) := Op Thread Var Reg × Value

variable {Q T X R A B : Type}

inductive Path (M : Machine Q T X R) : Q → List (Input T X R A) → Q → Prop
  | nil (q) : Path M q [] q
  | cons {q s t op v tail} :
      M.edge q op s → Path M s tail t → Path M q ((op, v) :: tail) t

/-- Definition 1 and the reachability assumption immediately following it.
Q supplies state names. The states of the automaton
are its initial state and transition endpoints. -/
def Machine.WellFormed (M : Machine Q T X R) : Prop :=
  (∃ regs : List R, ∀ r, r ∈ regs) ∧
  (∃ edges : List (Q × Op T X R × Q), ∀ q op s, M.edge q op s ↔ (q, op, s) ∈ edges) ∧
  ∀ q op s, M.edge q op s → ∃ xs : List (Input T X R Unit), Path M M.initial xs q

theorem Path.append {M : Machine Q T X R} {p q s : Q}
    {xs ys : List (Input T X R A)} (hxs : Path M p xs q) (hys : Path M q ys s) :
    Path M p (xs ++ ys) s := by
  induction hxs with
  | nil => exact hys
  | cons h _ ih => exact .cons h (ih hys)

theorem Path.split {M : Machine Q T X R} {p s : Q} {xs ys : List (Input T X R A)}
    (h : Path M p (xs ++ ys) s) :
    ∃ q, Path M p xs q ∧ Path M q ys s := by
  induction xs generalizing p with
  | nil => exact ⟨p, .nil _, h⟩
  | cons x xs ih =>
    rcases x with ⟨op, v⟩
    cases h with
    | cons step tail =>
      obtain ⟨q, first, last⟩ := ih tail
      exact ⟨q, .cons step first, last⟩

/-- Payload changes preserve the control path, by data independence (Lemma 2.3). -/
theorem Path.mapValues {M : Machine Q T X R} {p q : Q} {xs : List (Input T X R A)}
    (h : Path M p xs q) (f : A → B) :
    Path M p (xs.map fun x ↦ (x.1, f x.2)) q := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step ih

variable [DecidableEq R]

def update (mem : R → A) (dst : R) (v : A) : R → A :=
  fun a ↦ if a = dst then v else mem a

def execute (mem : R → A) : Input T X R A → R → A
  | (.write _ _ dst, v) => update mem dst v
  | (.read .., _) => mem
  | (.copy dst src, _) => update mem dst (mem src)

def replay (mem : R → A) (xs : List (Input T X R A)) : R → A :=
  xs.foldl execute mem

theorem replay_append (mem : R → A) (xs ys : List (Input T X R A)) :
    replay mem (xs ++ ys) = replay (replay mem xs) ys :=
  List.foldl_append

/-- Value renaming commutes with one operation. -/
theorem execute_map (f : A → B) (mem : R → A) (step : Input T X R A) :
    execute (fun a ↦ f (mem a)) (step.1, f step.2) = fun a ↦ f (execute mem step a) := by
  rcases step with ⟨op, v⟩
  funext a
  cases op <;> simp only [execute, update] <;> split <;> rfl

theorem replay_map (f : A → B) (mem : R → A) (xs : List (Input T X R A)) :
    replay (fun a ↦ f (mem a)) (xs.map fun x ↦ (x.1, f x.2)) =
      fun a ↦ f (replay mem xs a) := by
  induction xs generalizing mem with
  | nil => rfl
  | cons x xs ih =>
    change replay (execute (fun a ↦ f (mem a)) (x.1, f x.2))
      (xs.map fun y ↦ (y.1, f y.2)) = fun a ↦ f (replay (execute mem x) xs a)
    rw [execute_map, ih]

end RA
