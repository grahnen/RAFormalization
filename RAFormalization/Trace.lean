import RAFormalization.Machine
import RAFormalization.Graph

/-! Observable event traces and the value-renaming argument for Lemma 2.3. -/

namespace RA

inductive Kind where
  | write
  | read
  deriving DecidableEq

structure Event (T X A : Type) where
  kind : Kind
  thread : T
  var : X
  value : A

variable {T X R A B : Type} [DecidableEq R]

def Event.map (f : A → B) (ev : Event T X A) : Event T X B :=
  ⟨ev.kind, ev.thread, ev.var, f ev.value⟩

/-- Copies are silent. Writes use the supplied value and reads use the current store. -/
def events (mem : R → A) : List (Input T X R A) → List (Event T X A)
  | [] => []
  | step :: tail =>
    let next := events (execute mem step) tail
    match step.1 with
    | .write t x _ => ⟨.write, t, x, step.2⟩ :: next
    | .read t x a => ⟨.read, t, x, mem a⟩ :: next
    | .copy .. => next

theorem events_append (mem : R → A) (xs ys : List (Input T X R A)) :
    events mem (xs ++ ys) = events mem xs ++ events (replay mem xs) ys := by
  induction xs generalizing mem with
  | nil => rfl
  | cons op xs ih =>
    rcases op with ⟨op, value⟩
    cases op <;> simp only [List.cons_append, events, ih] <;> rfl

theorem events_map (f : A → B) (mem : R → A) (xs : List (Input T X R A)) :
    events (fun a ↦ f (mem a)) (xs.map fun x ↦ (x.1, f x.2)) =
      (events mem xs).map (Event.map f) := by
  induction xs generalizing mem with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨op, v⟩
    have stepMap := execute_map f mem (op, v)
    change execute (fun a ↦ f (mem a)) (op, f v) = _ at stepMap
    cases op <;> simp only [List.map_cons, events, stepMap, ih] <;> rfl

/-- Program order compares occurrence indices so repetitions of an event remain distinct. -/
def programOrder (es : List (Event T X A)) : Rel :=
  fun i j ↦ i < j ∧ ∃ e ∈ es[i]?, ∃ e' ∈ es[j]?, e.thread = e'.thread

def writeOn (es : List (Event T X A)) (x : X) (i : Nat) : Prop :=
  ∃ e ∈ es[i]?, e.kind = .write ∧ e.var = x

/-- Section 2.2. Only writes on the same variable must use distinct
values. Tagging below is a stronger construction used in Lemma 2.3. -/
def Differentiated (es : List (Event T X A)) : Prop :=
  ∀ (i j : Nat) (w w' : Event T X A), es[i]? = some w → es[j]? = some w' →
    w.kind = .write → w'.kind = .write → w.var = w'.var → w.value = w'.value → i = j

/-- Reads-from choices match prior writes. Initial values have no reads-from source here,
following the no-initial-read convention of Section 2.3.1. -/
def ReadsFrom (es : List (Event T X A)) (rf : Rel) : Prop :=
  (∀ i j, rf i j → i < j ∧
    ∃ w ∈ es[i]?, ∃ r ∈ es[j]?,
      w.kind = .write ∧ r.kind = .read ∧ w.var = r.var ∧ w.value = r.value) ∧
  ∀ j r, es[j]? = some r → r.kind = .read → ∃ i, rf i j ∧ ∀ k, rf k j → k = i

/-- A matching write supplies the read in any valid reads-from relation
on a differentiated trace. -/
theorem ReadsFrom.edge_of_match {es : List (Event T X A)} {rf : Rel}
    (valid : ReadsFrom es rf) (distinct : Differentiated es)
    {i j : Nat} {w r : Event T X A}
    (hw : es[i]? = some w) (hr : es[j]? = some r)
    (wk : w.kind = .write) (rk : r.kind = .read)
    (var : w.var = r.var) (value : w.value = r.value) : rf i j := by
  obtain ⟨k, edge, _⟩ := valid.2 j r hr rk
  obtain ⟨_, source, sourceAt, read, readAt, sourceKind, _, sourceVar, sourceValue⟩ :=
    valid.1 k j edge
  have sameRead := Option.some.inj ((Option.mem_def.mp readAt).symm.trans hr)
  subst read
  have sameWrite := distinct i k w source hw (Option.mem_def.mp sourceAt)
    wk sourceKind (var.trans sourceVar.symm) (value.trans sourceValue.symm)
  exact sameWrite.symm ▸ edge

theorem ReadsFrom.unique {es : List (Event T X A)} {rf rf' : Rel}
    (h : ReadsFrom es rf) (h' : ReadsFrom es rf') (distinct : Differentiated es) :
    rf = rf' := by
  have incl {u v : Rel} (hu : ReadsFrom es u) (hv : ReadsFrom es v)
      {i j} (edge : u i j) : v i j := by
    obtain ⟨_, _, hw, _, hr, wk, rk, var, val⟩ := hu.1 _ _ edge
    exact hv.edge_of_match distinct hw hr wk rk var val
  funext i j
  exact propext ⟨incl h h', incl h' h⟩

theorem ReadsFrom.map {es : List (Event T X A)} {rf : Rel}
    (h : ReadsFrom es rf) (f : A → B) : ReadsFrom (es.map (Event.map f)) rf := by
  constructor
  · intro i j edge
    obtain ⟨ij, w, hw, r, hr, wk, rk, vx, vv⟩ := h.1 i j edge
    refine ⟨ij, w.map f, ?_, r.map f, ?_, wk, rk, vx, congrArg f vv⟩
    · simp [List.getElem?_map, Option.mem_def.mp hw]
    · simp [List.getElem?_map, Option.mem_def.mp hr]
  · intro j r eq kind
    rw [List.getElem?_map] at eq
    cases hj : es[j]? with
    | none => simp [hj] at eq
    | some e =>
      simp [hj] at eq
      subst r
      exact h.2 j e hj kind

theorem programOrder_map (es : List (Event T X A)) (f : A → B) :
    programOrder (es.map (Event.map f)) = programOrder es := by
  funext i j
  apply propext
  simp only [programOrder, List.getElem?_map]
  cases es[i]? <;> cases es[j]? <;> simp [Event.map]

theorem writeOn_map (es : List (Event T X A)) (f : A → B) :
    writeOn (es.map (Event.map f)) = writeOn es := by
  funext x i
  apply propext
  simp only [writeOn, List.getElem?_map]
  cases es[i]? <;> simp [Event.map]

/-- Figures 6–7. Threadless initial writes are implicit. Under the
no-initial-read convention they have no incident edges in these rules. -/
def traceGraph (es : List (Event T X A)) (rf : Rel) : Graph X :=
  let base : Graph X := ⟨programOrder es, rf, fun _ _ _ ↦ False⟩
  { base with co := base.required (writeOn es) }

theorem traceGraph_map (es : List (Event T X A)) (f : A → B) (rf : Rel) :
    traceGraph (es.map (Event.map f)) rf = traceGraph es rf := by
  simp only [traceGraph, programOrder_map, writeOn_map]

theorem traceGraph_forward {es : List (Event T X A)} {rf : Rel} (h : ReadsFrom es rf) :
    Forward (join (traceGraph es rf).po (traceGraph es rf).rf) := by
  intro i j edge
  exact edge.elim And.left (fun e ↦ (h.1 i j e).1)

/-- A valid execution graph that fails WRA has an earliest violating read. -/
theorem firstWraViolation {es : List (Event T X A)} {rf : Rel} (h : ReadsFrom es rf)
    (bad : ¬ (traceGraph es rf).WRA (writeOn es)) :
    ∃ x a b c, a < b ∧ b < c ∧ c < es.length ∧ writeOn es x a ∧ writeOn es x b ∧
      (traceGraph es rf).hb a b ∧ (traceGraph es rf).hb b c ∧ rf a c ∧
      ∀ k, k ≤ c → ¬ (traceGraph es rf).BadPrefix (writeOn es) k := by
  classical
  have fwd := traceGraph_forward h
  apply Graph.firstBadRead fwd
  apply (Graph.badPrefix_iff fwd).mpr
  obtain ⟨x, a, b, c, wa, wb, ab, bc, ac⟩ := Classical.byContradiction bad
  obtain ⟨_, _, _, r, hr, _⟩ := h.1 a c ac
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp hr)
  exact ⟨x, a, b, c, bound, wa, wb, ab, bc, ac⟩

omit [DecidableEq R]

/-- Tag the input payloads by occurrence position. -/
def tag (n : Nat) : List (Input T X R A) → List (Input T X R (Nat × A))
  | [] => []
  | (op, v) :: tail => (op, n, v) :: tag (n + 1) tail

theorem tag_append (n : Nat) (xs ys : List (Input T X R A)) :
    tag n (xs ++ ys) = tag n xs ++ tag (n + xs.length) ys := by
  induction xs generalizing n with
  | nil => simp [tag]
  | cons op tail ih =>
    rcases op with ⟨op, value⟩
    simp only [List.cons_append, tag, ih, List.length_cons]
    rw [show n + 1 + tail.length = n + (tail.length + 1) by omega]

theorem tag_forget (n : Nat) (xs : List (Input T X R A)) :
    (tag n xs).map (fun x ↦ (x.1, x.2.2)) = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨op, v⟩
    simp [tag, ih]

theorem Path.tag {Q : Type} {M : Machine Q T X R} {p q : Q} {xs : List (Input T X R A)}
    (h : Path M p xs q) (n : Nat) : Path M p (RA.tag n xs) q := by
  induction h generalizing n with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step (ih (n + 1))

variable [DecidableEq R]

theorem tagged_write_lower (mem : R → Nat × A)
    (xs : List (Input T X R A)) {n : Nat} {e : Event T X (Nat × A)}
    (h : e ∈ events mem (tag n xs)) (kind : e.kind = .write) : n ≤ e.value.1 := by
  induction xs generalizing n mem with
  | nil => simp [tag, events] at h
  | cons step tail ih =>
    rcases step with ⟨op, v⟩
    cases op with
    | copy dst src =>
      exact Nat.le_trans (Nat.le_succ n) (ih _ h)
    | read t x src =>
      rcases List.mem_cons.mp h with eq | h
      · subst e
        cases kind
      · exact Nat.le_trans (Nat.le_succ n) (ih _ h)
    | write t x dst =>
      rcases List.mem_cons.mp h with eq | h
      · subst e
        exact Nat.le_refl n
      · exact Nat.le_trans (Nat.le_succ n) (ih _ h)

private theorem fresh_cons {es : List (Event T X (Nat × A))} {ev : Event T X (Nat × A)}
    (ih : ∀ {i j : Nat} {e e' : Event T X (Nat × A)}, es[i]? = some e → es[j]? = some e' →
      e.kind = .write → e'.kind = .write → e.value.1 = e'.value.1 → i = j)
    (head : ∀ e ∈ es, e.kind = .write → ev.kind = .write → ev.value.1 ≠ e.value.1)
    {i j : Nat} {e e' : Event T X (Nat × A)}
    (hi : (ev :: es)[i]? = some e) (hj : (ev :: es)[j]? = some e')
    (wi : e.kind = .write) (wj : e'.kind = .write) (value : e.value.1 = e'.value.1) :
    i = j := by
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      cases hi
      exact False.elim (head e' (List.mem_of_getElem? hj) wj wi value)
  | succ i =>
    cases j with
    | zero =>
      cases hj
      exact False.elim (head e (List.mem_of_getElem? hi) wi wj value.symm)
    | succ j => exact congrArg Nat.succ (ih hi hj wi wj value)

/-- Each tagged write has a distinct tag, even across different variables. -/
theorem tagged_writes_unique (mem : R → Nat × A) (xs : List (Input T X R A)) (n : Nat)
    {i j : Nat} {e e' : Event T X (Nat × A)}
    (hi : (events mem (tag n xs))[i]? = some e)
    (hj : (events mem (tag n xs))[j]? = some e')
    (wi : e.kind = .write) (wj : e'.kind = .write) (value : e.value.1 = e'.value.1) :
    i = j := by
  induction xs generalizing n mem i j e e' with
  | nil => simp [tag, events] at hi
  | cons step tail ih =>
    rcases step with ⟨op, v⟩
    cases op with
    | copy dst src => exact ih _ _ hi hj wi wj value
    | read t x src =>
      exact fresh_cons (fun h h' w w' eq ↦ ih _ _ h h' w w' eq)
        (fun _ _ _ impossible ↦ by cases impossible) hi hj wi wj value
    | write t x dst =>
      refine fresh_cons (fun h h' w w' eq ↦ ih _ _ h h' w w' eq) ?_ hi hj wi wj value
      intro r hr wr _ eq
      have lower := tagged_write_lower _ tail hr wr
      change n = r.value.1 at eq
      omega

/-- If the tagged trace has a reads-from relation, its source choices are unique. -/
theorem tagged_rf_unique (mem : R → Nat × A) (xs : List (Input T X R A)) (n : Nat)
    {rf rf' : Rel} (h : ReadsFrom (events mem (tag n xs)) rf)
    (h' : ReadsFrom (events mem (tag n xs)) rf') : rf = rf' := by
  apply h.unique h'
  intro i j e e' hi hj wk wk' _ eq
  exact tagged_writes_unique mem xs n hi hj wk wk' (congrArg Prod.fst eq)

/-- In a well-formed tagged graph, the value observed by a read identifies its write. -/
theorem tagged_rf_iff (mem : R → Nat × A) (xs : List (Input T X R A)) (n : Nat)
    {rf : Rel} (h : ReadsFrom (events mem (tag n xs)) rf)
    {i j : Nat} {w r : Event T X (Nat × A)}
    (hw : (events mem (tag n xs))[i]? = some w)
    (hr : (events mem (tag n xs))[j]? = some r)
    (wk : w.kind = .write) (rk : r.kind = .read) :
    rf i j ↔ w.value.1 = r.value.1 := by
  constructor
  · intro edge
    obtain ⟨_, w', hw', r', hr', _, _, _, eq⟩ := h.1 i j edge
    have ew := Option.some.inj (hw.symm.trans (Option.mem_def.mp hw'))
    have er := Option.some.inj (hr.symm.trans (Option.mem_def.mp hr'))
    rw [ew, er, eq]
  · intro eq
    obtain ⟨k, edge, _⟩ := h.2 j r hr rk
    obtain ⟨_, w', hw', r', hr', wk', _, _, val⟩ := h.1 k j edge
    have er := Option.some.inj (hr.symm.trans (Option.mem_def.mp hr'))
    subst r'
    have ei := tagged_writes_unique mem xs n hw (Option.mem_def.mp hw') wk wk'
      (eq.trans (congrArg Prod.fst val).symm)
    exact ei ▸ edge

theorem tagged_rf_forget {xs : List (Input T X R A)} {rf : Rel} (zero : A)
    (h : ReadsFrom (events (fun _ ↦ (0, zero)) (tag 1 xs)) rf) :
    ReadsFrom (events (fun _ ↦ zero) xs) rf := by
  have mapped := h.map Prod.snd
  rwa [← events_map, tag_forget] at mapped

/-- A consistent graph for the tagged run is also a consistent graph for the original
run, with the same event indices, program order, reads-from and coherence requirements. -/
theorem tagged_consistent_forget (xs : List (Input T X R A)) (zero : A)
    (accept : Graph X → (X → Nat → Prop) → Prop)
    (h : ∃ rf, ReadsFrom (events (fun _ ↦ (0, zero)) (tag 1 xs)) rf ∧
      accept (traceGraph (events (fun _ ↦ (0, zero)) (tag 1 xs)) rf)
        (writeOn (events (fun _ ↦ (0, zero)) (tag 1 xs)))) :
    ∃ rf, ReadsFrom (events (fun _ ↦ zero) xs) rf ∧
      accept (traceGraph (events (fun _ ↦ zero) xs) rf)
        (writeOn (events (fun _ ↦ zero) xs)) := by
  obtain ⟨rf, hr, ha⟩ := h
  have forget : (events (fun _ ↦ (0, zero)) (tag 1 xs)).map (Event.map Prod.snd) =
      events (fun _ ↦ zero) xs := by
    rw [← events_map, tag_forget]
  refine ⟨rf, tagged_rf_forget zero hr, ?_⟩
  rw [← forget, traceGraph_map, writeOn_map]
  exact ha

end RA
