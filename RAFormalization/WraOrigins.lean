import RAFormalization.Machine

/-! The register dependencies of Section 3.2 and Appendix B. -/

namespace RA

variable {Q T X R A B : Type} [DecidableEq R]

/-- The predecessor of a register across a copy. -/
def copyRegister (dst src reg : R) : R :=
  if reg = dst then src else reg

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

/-- The current value of a register can later be read on a variable. -/
inductive Live (M : Machine Q T X R) : Q → R → X → Prop
  | read {q s t x a} : M.edge q (.read t x a) s → Live M q a x
  | back {q s op a b x} :
      M.edge q op s → predecessor op a = some b → Live M s a x → Live M q b x

/-- Some read can get its value from the initial store. -/
def ReadsInitialOrigin (M : Machine Q T X R) : Prop :=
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

/-- The tracked target read returns the source write's payload for every
assignment of write payloads to the intervening operations. -/
theorem replay_written_value_of_origin (mem : R → A) (value : A)
    {mid : List (Input T X R Unit)} {concrete : List (Input T X R A)} {dst src : R}
    (operations : concrete.map Prod.fst = mid.map Prod.fst)
    (h : origin mid src = some dst) :
    replay (update mem dst value) concrete src = value := by
  rw [replay_origin_some _ ((origin_eq_of_operations operations src).trans h)]
  simp [update]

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

/-- An initial value reaches a read exactly when its register has an origin at the initial cut. -/
theorem initialOrigin_iff (M : Machine Q T X R) :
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

/-- A reachable write can supply a read on a different variable. -/
def MismatchUnsafe (M : Machine Q T X R) : Prop :=
  ∃ (pre : List (Input T X R Unit)), ∃ q s t y dst x,
    Path M M.initial pre q ∧ M.edge q (.write t y dst) s ∧ y ≠ x ∧ Live M s dst x

/-- A variable mismatch occurs when the read traces back to a write on another variable. -/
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
