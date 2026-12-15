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
Q supplies state names (e.g. Nat in examples). The states of the automaton
are its initial state and transition endpoints. -/
def Machine.WellFormed (M : Machine Q T X R) : Prop :=
  (∃ regs : List R, ∀ r, r ∈ regs) ∧
  (∃ vars : List X, ∀ x, x ∈ vars) ∧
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

/-- Lemma 4.4's one-step simulation for any value abstraction. -/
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

/-- Trace the register holding a value one step backward. A write to that register stops it. -/
def predecessor (op : Op T X R) (a : R) : Option R :=
  match op with
  | .write _ _ dst => if a = dst then none else some a
  | .read .. => some a
  | .copy dst src => some (if a = dst then src else a)

theorem predecessor_correct (mem : R → A) (step : Input T X R A) (a : R) :
    execute mem step a = ((predecessor step.1 a).map mem).getD step.2 := by
  rcases step with ⟨op, v⟩
  cases op <;> simp [execute, update, predecessor] <;> split <;> simp_all

/-- Figures 9 and 10, rules 1 and 3–7. The variable is retained for
Figure 10 and projected away for Figure 9. The captions require a ≠ b
on copies. Rule 7 places no restriction on c. -/
inductive PrintedLive (M : Machine Q T X R) : Q → R → X → Prop
  | read : M.edge q (.read t x a) s → PrintedLive M q a x
  | copySource : M.edge q (.copy a b) s → a ≠ b → PrintedLive M s b x → PrintedLive M q b x
  | copyTarget : M.edge q (.copy a b) s → a ≠ b → PrintedLive M s a x → PrintedLive M q b x
  | readTransparent : M.edge q (.read t y a) s → PrintedLive M s b x → PrintedLive M q b x
  | writeTransparent : M.edge q (.write t y a) s → a ≠ b → PrintedLive M s b x → PrintedLive M q b x
  | copy : M.edge q (.copy a b) s → a ≠ b → PrintedLive M s c x → PrintedLive M q c x

/-- Exact register provenance. In Figures 9–10 this guards rule 7 at
the destination and treats self-copies as identity steps. -/
inductive Live (M : Machine Q T X R) : Q → R → X → Prop
  | read {q s t x a} : M.edge q (.read t x a) s → Live M q a x
  | back {q s op a b x} :
      M.edge q op s → predecessor op a = some b → Live M s a x → Live M q b x

/-- Figure 9, rule 2. -/
def GhostUnsafe (M : Machine Q T X R) : Prop :=
  ∃ a x, Live M M.initial a x

/-- Track precisely the origin of a register along a prefix. -/
def origin (xs : List (Input T X R A)) (a : R) : Option R :=
  match xs with
  | [] => some a
  | (op, _) :: tail => (origin tail a).bind (predecessor op)

theorem origin_append (xs ys : List (Input T X R A)) (a : R) :
    origin (xs ++ ys) a = (origin ys a).bind (origin xs) := by
  induction xs with
  | nil => simp only [List.nil_append]; cases origin ys a <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append, origin, ih]
    cases origin ys a <;> rfl

/-- The register of origin depends only on the operations, never on payloads. -/
theorem origin_eq_of_operations {xs : List (Input T X R A)} {ys : List (Input T X R B)}
    (operations : xs.map Prod.fst = ys.map Prod.fst) (a : R) :
    origin xs a = origin ys a := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at operations
  | cons x xs ih =>
    cases ys with
    | nil => simp at operations
    | cons y ys =>
      rcases x with ⟨op, v⟩
      rcases y with ⟨op', v'⟩
      simp only [List.map_cons, List.cons.injEq] at operations
      obtain ⟨rfl, same⟩ := operations
      simp only [origin, ih same]

/-- Backward register tracking preserves the concrete value across the prefix. -/
theorem replay_origin_some (mem : R → A) {xs : List (Input T X R A)} {a b : R}
    (orig : origin xs a = some b) : replay mem xs a = mem b := by
  induction xs generalizing mem b with
  | nil =>
    simp [origin] at orig
    subst b
    rfl
  | cons step tail ih =>
    rcases step with ⟨op, v⟩
    cases ht : origin tail a with
    | none => simp [origin, ht] at orig
    | some c =>
      have pred : predecessor op c = some b := by simpa [origin, ht] using orig
      change replay (execute mem (op, v)) tail a = mem b
      rw [ih (execute mem (op, v)) ht, predecessor_correct]
      simp [pred]

theorem live_iff {M : Machine Q T X R} {q : Q} {b : R} {x : X} :
    Live M q b x ↔
      ∃ (xs : List (Input T X R Unit)), ∃ s s' t a,
        Path M q xs s ∧ M.edge s (.read t x a) s' ∧ origin xs a = some b := by
  constructor
  · intro h
    induction h with
    | read step => exact ⟨[], _, _, _, _, .nil _, step, rfl⟩
    | @back q s op a b x step pred _ ih =>
      obtain ⟨xs, finish, next, t, r, path, read, orig⟩ := ih
      exact ⟨(op, ()) :: xs, finish, next, t, r, .cons step path, read, by
        simpa [origin, orig] using pred⟩
  · rintro ⟨xs, s, s', t, a, path, read, orig⟩
    induction path generalizing b with
    | nil =>
      simp [origin] at orig
      subst b
      exact .read read
    | @cons q next s op v tail step _ ih =>
      cases h : origin tail a with
      | none => simp [origin, h] at orig
      | some c =>
        exact .back step (by simpa [origin, h] using orig) (ih read h)

private theorem replay_written (mem : R → Bool) (xs : List (Input T X R A)) (a : R) :
    replay mem (xs.map fun step ↦ (step.1, true)) a =
      ((origin xs a).map mem).getD true := by
  induction xs generalizing mem with
  | nil => rfl
  | cons step tail ih =>
    rcases step with ⟨op, v⟩
    change replay (execute mem (op, true)) (tail.map fun step ↦ (step.1, true)) a = _
    rw [ih]
    simp only [origin]
    cases orig : origin tail a with
    | none => rfl
    | some b => exact predecessor_correct mem (op, true) b

/-- Replaying with false initially and true for each write detects initial-value provenance. -/
theorem origin_iff_unwritten (xs : List (Input T X R A)) (a : R) :
    (origin xs a).isSome ↔
      replay (fun _ ↦ false) (xs.map fun step ↦ (step.1, true)) a = false := by
  rw [replay_written]
  cases origin xs a <;> simp

/-- Proposition 3.3, semantic correctness of the backward rule closure. -/
theorem ghost_unsafe_iff (M : Machine Q T X R) :
    (∃ a x, Live M M.initial a x) ↔
      ∃ (xs : List (Input T X R Unit)), ∃ s s' t x a,
        Path M M.initial xs s ∧ M.edge s (.read t x a) s' ∧ (origin xs a).isSome := by
  constructor
  · rintro ⟨b, x, h⟩
    obtain ⟨xs, s, s', t, a, path, read, orig⟩ := live_iff.mp h
    exact ⟨xs, s, s', t, x, a, path, read, by simp [orig]⟩
  · rintro ⟨xs, s, s', t, x, a, path, read, orig⟩
    cases eq : origin xs a with
    | none => simp [eq] at orig
    | some b => exact ⟨b, x, live_iff.mpr ⟨xs, s, s', t, a, path, read, eq⟩⟩

/-- A mismatched write is reported at a reachable control state (Figure 10, rule 2). -/
def MismatchUnsafe (M : Machine Q T X R) : Prop :=
  ∃ (pre : List (Input T X R Unit)), ∃ q s t y dst x,
    Path M M.initial pre q ∧ M.edge q (.write t y dst) s ∧ y ≠ x ∧ Live M s dst x

/-- Proposition 3.4, semantic correctness with the copy-destination side condition. -/
theorem mismatch_unsafe_iff (M : Machine Q T X R) :
    MismatchUnsafe M ↔
      ∃ (pre mid : List (Input T X R Unit)), ∃ q s u v t t' y x dst src,
        Path M M.initial pre q ∧ M.edge q (.write t y dst) s ∧ Path M s mid u ∧
        M.edge u (.read t' x src) v ∧ y ≠ x ∧ origin mid src = some dst := by
  constructor
  · rintro ⟨pre, q, s, t, y, dst, x, path, write, ne, live⟩
    obtain ⟨mid, u, v, t', src, suffix, read, orig⟩ := live_iff.mp live
    exact ⟨pre, mid, q, s, u, v, t, t', y, x, dst, src, path, write, suffix, read, ne, orig⟩
  · rintro ⟨pre, mid, q, s, u, v, t, t', y, x, dst, src, path, write, suffix, read, ne, orig⟩
    exact ⟨pre, q, s, t, y, dst, x, path, write, ne,
      live_iff.mpr ⟨mid, u, v, t', src, suffix, read, orig⟩⟩

end RA
