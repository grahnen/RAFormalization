import RAFormalization.WraGraphInvariant

/-! Relating transition positions to observable-event indices. -/

namespace RA.Algorithm2

variable {T X R A : Type} [DecidableEq R]

/-- Visible events labeled with the position of the operation that emitted them. -/
def positionedEvents (n : Nat) (mem : R → Nat × A) :
    List (Input T X R A) → List (Nat × Event T X (Nat × A))
  | [] => []
  | (op, payload) :: tail =>
    let next := positionedEvents (n + 1) (execute mem (op, n, payload)) tail
    match op with
    | .write t x _ => (n, ⟨.write, t, x, (n, payload)⟩) :: next
    | .read t x a => (n, ⟨.read, t, x, mem a⟩) :: next
    | .copy .. => next

theorem positionedEvents_forget (n : Nat) (mem : R → Nat × A)
    (ops : List (Input T X R A)) :
    (positionedEvents n mem ops).map Prod.snd = events mem (tag n ops) := by
  induction ops generalizing n mem with
  | nil => rfl
  | cons step tail ih =>
    rcases step with ⟨op, payload⟩
    cases op <;> simp [positionedEvents, events, tag, ih]

theorem positionedEvents_lower (n : Nat) (mem : R → Nat × A)
    (ops : List (Input T X R A)) {event : Nat × Event T X (Nat × A)}
    (member : event ∈ positionedEvents n mem ops) : n ≤ event.1 := by
  induction ops generalizing n mem with
  | nil => simp [positionedEvents] at member
  | cons step tail ih =>
    rcases step with ⟨op, payload⟩
    cases op with
    | copy dst src =>
      exact Nat.le_trans (Nat.le_succ n) (ih _ _ member)
    | write t x a =>
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.le_refl n
      · exact Nat.le_trans (Nat.le_succ n) (ih _ _ later)
    | read t x a =>
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.le_refl n
      · exact Nat.le_trans (Nat.le_succ n) (ih _ _ later)

theorem positionedEvents_increasing (n : Nat) (mem : R → Nat × A)
    (ops : List (Input T X R A)) :
    (positionedEvents n mem ops).Pairwise (fun a b ↦ a.1 < b.1) := by
  induction ops generalizing n mem with
  | nil => exact .nil
  | cons step tail ih =>
    rcases step with ⟨op, payload⟩
    cases op with
    | copy dst src => exact ih _ _
    | write t x a => exact .cons (fun _ h ↦ positionedEvents_lower _ _ _ h) (ih _ _)
    | read t x a => exact .cons (fun _ h ↦ positionedEvents_lower _ _ _ h) (ih _ _)

theorem positionedEvents_writeTag (n : Nat) (mem : R → Nat × A)
    (ops : List (Input T X R A)) {atPos : Nat} {e : Event T X (Nat × A)}
    (member : (atPos, e) ∈ positionedEvents n mem ops) (kind : e.kind = .write) :
    e.value.1 = atPos := by
  induction ops generalizing n mem with
  | nil => simp [positionedEvents] at member
  | cons step tail ih =>
    rcases step with ⟨op, payload⟩
    cases op with
    | copy dst src => exact ih _ _ member
    | write t x a =>
      rcases List.mem_cons.mp member with head | later
      · cases head
        rfl
      · exact ih _ _ later
    | read t x a =>
      rcases List.mem_cons.mp member with head | later
      · cases head
        cases kind
      · exact ih _ _ later

section Positions

variable {E : Type} (positions : List (Nat × E))

def HasPosition (position : Nat) : Prop :=
  ∃ (j : Nat) (e : E), positions[j]? = some (position, e)

noncomputable def eventIndex (position : Nat) : Nat := by
  classical
  exact if h : HasPosition positions position then h.choose else 0

def Label (position : Nat) (event : E) : Prop :=
  (position, event) ∈ positions

theorem index_order
    (ordered : positions.Pairwise (fun a b ↦ a.1 < b.1))
    {i j p q : Nat} {a b : E} (left : positions[i]? = some (p, a))
    (right : positions[j]? = some (q, b)) (lt : i < j) : p < q := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hj, hf⟩ := List.getElem?_eq_some_iff.mp right
  have cmp := List.pairwise_iff_getElem.mp ordered i j hi hj lt
  simpa [he, hf] using cmp

theorem index_unique
    (ordered : positions.Pairwise (fun a b ↦ a.1 < b.1))
    {i j p : Nat} {a b : E} (left : positions[i]? = some (p, a))
    (right : positions[j]? = some (p, b)) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (Nat.lt_irrefl p (index_order positions ordered left right lt))
  · exact eq
  · exact False.elim (Nat.lt_irrefl p (index_order positions ordered right left gt))

theorem label_index
    (ordered : positions.Pairwise (fun a b ↦ a.1 < b.1))
    {p : Nat} {event : E} (label : Label positions p event) :
    positions[eventIndex positions p]? = some (p, event) := by
  classical
  obtain ⟨j, bound, value⟩ := List.mem_iff_getElem.mp label
  have found : positions[j]? = some (p, event) := List.getElem?_eq_some_iff.mpr ⟨bound, value⟩
  have existsPosition : HasPosition positions p := ⟨j, event, found⟩
  unfold eventIndex
  rw [dif_pos existsPosition]
  obtain ⟨other, otherFound⟩ := existsPosition.choose_spec
  rw [index_unique positions ordered otherFound found]
  exact found

theorem label_unique
    (ordered : positions.Pairwise (fun a b ↦ a.1 < b.1))
    {p : Nat} {a b : E} (left : Label positions p a) (right : Label positions p b) : a = b :=
  congrArg Prod.snd (Option.some.inj
    ((label_index positions ordered left).symm.trans (label_index positions ordered right)))

noncomputable def observation (position : Nat) : Option E := by
  classical
  exact if HasPosition positions position then positions[eventIndex positions position]?.map Prod.snd
    else none

theorem observation_iff
    (ordered : positions.Pairwise (fun a b ↦ a.1 < b.1))
    {p : Nat} {event : E} :
    observation positions p = some event ↔ Label positions p event := by
  classical
  unfold observation
  by_cases present : HasPosition positions p
  · rw [if_pos present]
    obtain ⟨e, index⟩ := present.choose_spec
    have found : positions[eventIndex positions p]? = some (p, e) := by
      unfold eventIndex
      rwa [dif_pos present]
    rw [found]
    constructor
    · intro eq
      have ee : e = event := Option.some.inj eq
      subst event
      exact List.mem_of_getElem? found
    · intro label
      have actual := label_index positions ordered label
      exact congrArg (fun v : Nat × E ↦ v.2) (Option.some.inj (found.symm.trans actual))
        |> congrArg some
  · rw [if_neg present]
    constructor
    · intro no
      cases no
    · intro label
      have found := label_index positions ordered label
      exact False.elim (present ⟨_, _, found⟩)

theorem position_order
    (ordered : positions.Pairwise (fun a b ↦ a.1 < b.1)) {i j p q : Nat} {a b : E}
    (left : positions[i]? = some (p, a)) (right : positions[j]? = some (q, b))
    (lt : p < q) : i < j := by
  rcases Nat.lt_trichotomy i j with less | equal | more
  · exact less
  · subst j
    have eq := congrArg Prod.fst (Option.some.inj (left.symm.trans right))
    change p = q at eq
    omega
  · exact False.elim (Nat.lt_asymm lt (index_order positions ordered right left more))

end Positions


theorem observedIndex (ps : List (Nat × Event T X (Nat × A)))
    (sorted : ps.Pairwise (fun a b ↦ a.1 < b.1))
    {p : Nat} {e : Event T X (Nat × A)} (label : observation ps p = some e) :
    (ps.map Prod.snd)[eventIndex ps p]? = some e := by
  rw [List.getElem?_map, label_index ps sorted ((observation_iff ps sorted).mp label)]
  rfl

noncomputable def interpretationOf (ps : List (Nat × Event T X (Nat × A)))
    (sorted : ps.Pairwise (fun a b ↦ a.1 < b.1)) (store : Nat → R → Nat)
    (rf : Rel) (valid : ReadsFrom (ps.map Prod.snd) rf) : Interpretation T X R where
  graph :=
    ⟨fun i j ↦ HasPosition ps i ∧ HasPosition ps j ∧
        programOrder (ps.map Prod.snd) (eventIndex ps i) (eventIndex ps j),
      fun i j ↦ HasPosition ps i ∧ HasPosition ps j ∧ rf (eventIndex ps i) (eventIndex ps j),
      fun _ _ _ ↦ False⟩
  thread := fun i ↦ (observation ps i).map Event.thread
  readVar := fun i ↦ (observation ps i).bind fun e ↦ if e.kind = .read then some e.var else none
  writeOn := fun x i ↦ ∃ e, observation ps i = some e ∧ e.kind = .write ∧ e.var = x
  store := store
  programEdge := by
    intro i j t lt hi hj
    cases eqi : observation ps i with
    | none => simp [eqi] at hi
    | some e =>
      cases eqj : observation ps j with
      | none => simp [eqj] at hj
      | some f =>
        have li := label_index ps sorted ((observation_iff ps sorted).mp eqi)
        have lj := label_index ps sorted ((observation_iff ps sorted).mp eqj)
        have lookupI := observedIndex ps sorted eqi
        have lookupJ := observedIndex ps sorted eqj
        refine ⟨⟨_, _, li⟩, ⟨_, _, lj⟩, position_order ps sorted li lj lt, e,
          Option.mem_def.mpr lookupI, f, Option.mem_def.mpr lookupJ, ?_⟩
        simpa [eqi, eqj] using
          (show e.thread = t from by simpa [eqi] using hi).trans
            (show f.thread = t from by simpa [eqj] using hj).symm
  readVariable := by
    rintro i j x ⟨e, he, _, ex⟩ ⟨_, has, edge⟩
    obtain ⟨_, ew, hw, er, hr, _, read, same, _⟩ := valid.1 _ _ edge
    have eqw := Option.some.inj ((observedIndex ps sorted he).symm.trans (Option.mem_def.mp hw))
    obtain ⟨_, f, atF⟩ := has
    have seen : observation ps j = some f :=
      (observation_iff ps sorted).mpr (List.mem_of_getElem? atF)
    have eqr := Option.some.inj ((observedIndex ps sorted seen).symm.trans (Option.mem_def.mp hr))
    subst ew
    subst er
    simp [seen, read, ← same, ex]

noncomputable def interpretationOf_projects
    (ps : List (Nat × Event T X (Nat × A))) (sorted : ps.Pairwise (fun a b ↦ a.1 < b.1))
    (store : Nat → R → Nat) (rf : Rel) (valid : ReadsFrom (ps.map Prod.snd) rf) :
    (interpretationOf ps sorted store rf valid).Projects (ps.map Prod.snd) rf where
  eventIndex := eventIndex ps
  po := fun h ↦ h.2.2
  readsFrom := fun h ↦ h.2.2
  write := by
    rintro x i ⟨e, label, kind, same⟩
    exact ⟨e, Option.mem_def.mpr (observedIndex ps sorted label), kind, same⟩


theorem interpretationOf_read
    (n : Nat) (mem : R → Nat × A) (ops : List (Input T X R A))
    (store : Nat → R → Nat) (rf : Rel)
    (valid : ReadsFrom ((positionedEvents n mem ops).map Prod.snd) rf)
    {i : Nat} {e : Event T X (Nat × A)}
    (observe : observation (positionedEvents n mem ops) i = some e) (read : e.kind = .read) :
    (interpretationOf (positionedEvents n mem ops) (positionedEvents_increasing n mem ops)
      store rf valid).graph.rf e.value.1 i := by
  let ps := positionedEvents n mem ops
  have sorted := positionedEvents_increasing n mem ops
  have iAt := label_index ps sorted ((observation_iff ps sorted).mp observe)
  obtain ⟨j, edge, _⟩ := valid.2 _ _ (observedIndex ps sorted observe) read
  obtain ⟨_, w, hw, e', he', wk, _, _, value⟩ := valid.1 _ _ edge
  have eEq := Option.some.inj
    ((observedIndex ps sorted observe).symm.trans (Option.mem_def.mp he'))
  subst e'
  have looked := Option.mem_def.mp hw
  change (ps.map Prod.snd)[j]? = some w at looked
  rw [List.getElem?_map] at looked
  cases jAt : ps[j]? with
  | none => simp [jAt] at looked
  | some item =>
    obtain ⟨pos, event⟩ := item
    have eq : event = w := by simpa [jAt] using looked
    subst event
    have writeTag := positionedEvents_writeTag n mem ops (List.mem_of_getElem? jAt) wk
    have posEq : pos = e.value.1 := writeTag.symm.trans (congrArg Prod.fst value)
    rw [posEq] at jAt
    have indexEq := index_unique ps sorted jAt
      (label_index ps sorted (List.mem_of_getElem? jAt))
    refine ⟨⟨j, _, jAt⟩, ⟨_, _, iAt⟩, ?_⟩
    change rf (eventIndex ps e.value.1) (eventIndex ps i)
    rwa [← indexEq]

def snapshot (n : Nat) (mem : R → Nat × A) (ops : List (Input T X R A))
    (cut : Nat) : R → Nat × A :=
  replay mem ((tag n ops).take (cut - n))

theorem snapshot_at (n : Nat) (mem : R → Nat × A) (ops : List (Input T X R A)) :
    snapshot n mem ops n = mem := by simp [snapshot, replay]

theorem snapshot_step (n cut : Nat) (mem : R → Nat × A)
    (step : Input T X R A) (tail : List (Input T X R A)) (after : n + 1 ≤ cut) :
    snapshot n mem (step :: tail) cut =
      snapshot (n + 1) (execute mem (step.1, n, step.2)) tail cut := by
  rcases step with ⟨op, payload⟩
  have lengthEq : cut - n = (cut - (n + 1)) + 1 := by omega
  unfold snapshot
  rw [lengthEq]
  rfl

theorem realizes_from (I : Interpretation T X R) (label : Nat → Option (Event T X (Nat × A)))
    (thread : ∀ i, I.thread i = (label i).map Event.thread)
    (readVar : ∀ i, I.readVar i =
      (label i).bind (fun e ↦ if e.kind = .read then some e.var else none))
    (writeLabel : ∀ {i e}, label i = some e → e.kind = .write → I.writeOn e.var i)
    (readLabel : ∀ {i e}, label i = some e → e.kind = .read → I.graph.rf e.value.1 i)
    (n : Nat) (mem : R → Nat × A) (ops : List (Input T X R A))
    (labels : ∀ {i e}, (i, e) ∈ positionedEvents n mem ops → label i = some e)
    (registers : ∀ k, n ≤ k → I.store k = fun a ↦ (snapshot n mem ops k a).1) :
    I.Realizes n ops := by
  induction ops generalizing n mem with
  | nil => trivial
  | cons step tail ih =>
    rcases step with ⟨op, payload⟩
    let next := execute mem (op, n, payload)
    have regsNext (k : Nat) (later : n + 1 ≤ k) :
        I.store k = fun a ↦ (snapshot (n + 1) next tail k a).1 := by
      rw [registers k (by omega), snapshot_step n k mem (op, payload) tail later]
    have now : I.store n = fun a ↦ (mem a).1 := by
      rw [registers n (Nat.le_refl _), snapshot_at]
    have after : I.store (n + 1) = fun a ↦ (next a).1 := by
      rw [regsNext _ (Nat.le_refl _), snapshot_at]
    refine ⟨?_, ih (n + 1) next ?_ regsNext⟩
    · cases op with
      | write t x dst =>
        have found : label n = some ⟨.write, t, x, (n, payload)⟩ :=
          labels (List.mem_cons_self)
        refine ⟨by simp [thread, found], writeLabel found rfl, ?_⟩
        rw [after, now]
        funext a
        by_cases eq : a = dst <;> simp [next, execute, update, eq]
      | read t x src =>
        have found : label n = some ⟨.read, t, x, mem src⟩ :=
          labels (List.mem_cons_self)
        refine ⟨by simp [thread, found], by simp [readVar, found], ?_, ?_⟩
        · rw [now]
          exact readLabel found rfl
        · rw [after, now]
          rfl
      | copy dst src =>
        change I.store (n + 1) = update (I.store n) dst (I.store n src)
        rw [after, now]
        funext a
        by_cases eq : a = dst <;> simp [next, execute, update, eq]
    · intro i e member
      apply labels
      cases op with
      | write => exact List.mem_cons_of_mem _ member
      | read => exact List.mem_cons_of_mem _ member
      | copy => exact member

def transitionPosition (ps : List (Nat × E)) (index : Nat) : Nat :=
  (ps[index]?.map Prod.fst).getD 0

theorem transitionPosition_at (ps : List (Nat × E)) {index : Nat} {e : E}
    (visible : (ps.map Prod.snd)[index]? = some e) :
    ps[index]? = some (transitionPosition ps index, e) := by
  rw [List.getElem?_map] at visible
  cases atIndex : ps[index]? with
  | none => simp [atIndex] at visible
  | some pair =>
    obtain ⟨position, event⟩ := pair
    have eq : event = e := by simpa [atIndex] using visible
    subst event
    simp [transitionPosition, atIndex]

theorem transitionPosition_index (ps : List (Nat × E))
    (ordered : ps.Pairwise (fun a b ↦ a.1 < b.1)) {i : Nat} {e : E}
    (visible : (ps.map Prod.snd)[i]? = some e) :
    eventIndex ps (transitionPosition ps i) = i := by
  have present := transitionPosition_at ps visible
  have atIndex := label_index ps ordered (List.mem_of_getElem? present)
  exact index_unique ps ordered atIndex present

omit [DecidableEq R] in
/-- The interpretation at transition indices also reflects violations in
the observable graph. In particular, silence neither creates nor erases a witness. -/
theorem interpretationOf_reflectsWRA
    (ps : List (Nat × Event T X (Nat × A))) (sorted : ps.Pairwise (fun a b ↦ a.1 < b.1))
    (store : Nat → R → Nat) (rf : Rel) (valid : ReadsFrom (ps.map Prod.snd) rf)
    (safe : (interpretationOf ps sorted store rf valid).graph.WRA
      (interpretationOf ps sorted store rf valid).writeOn) :
    (traceGraph (ps.map Prod.snd) rf).WRA (writeOn (ps.map Prod.snd)) := by
  let I := interpretationOf ps sorted store rf valid
  let pos := transitionPosition ps
  have po' {i j} (po : programOrder (ps.map Prod.snd) i j) : I.graph.po (pos i) (pos j) := by
    obtain ⟨lt, e, ei, f, fj, same⟩ := po
    have ei' := Option.mem_def.mp ei
    have fj' := Option.mem_def.mp fj
    have source : HasPosition ps (pos i) := ⟨i, e, transitionPosition_at ps ei'⟩
    have target : HasPosition ps (pos j) := ⟨j, f, transitionPosition_at ps fj'⟩
    refine ⟨source, target, ?_⟩
    change programOrder (ps.map Prod.snd)
      (eventIndex ps (transitionPosition ps i)) (eventIndex ps (transitionPosition ps j))
    rw [transitionPosition_index ps sorted ei', transitionPosition_index ps sorted fj']
    exact ⟨lt, e, ei, f, fj, same⟩
  have rf' {i j} (edge : rf i j) : I.graph.rf (pos i) (pos j) := by
    obtain ⟨_, e, ei, f, fj, _⟩ := valid.1 i j edge
    have ei' := Option.mem_def.mp ei
    have fj' := Option.mem_def.mp fj
    have source : HasPosition ps (pos i) := ⟨i, e, transitionPosition_at ps ei'⟩
    have target : HasPosition ps (pos j) := ⟨j, f, transitionPosition_at ps fj'⟩
    refine ⟨source, target, ?_⟩
    change rf (eventIndex ps (transitionPosition ps i)) (eventIndex ps (transitionPosition ps j))
    rwa [transitionPosition_index ps sorted ei', transitionPosition_index ps sorted fj']
  have write' {x i} (write : writeOn (ps.map Prod.snd) x i) : I.writeOn x (pos i) := by
    obtain ⟨e, ei, wk, var⟩ := write
    have atPos := transitionPosition_at ps (Option.mem_def.mp ei)
    exact ⟨e, (observation_iff ps sorted).mpr (List.mem_of_getElem? atPos), wk, var⟩
  have reach {i j} (path : Reach (join (programOrder (ps.map Prod.snd)) rf) i j) :
      I.graph.hb (pos i) (pos j) := by
    have step {a b} (edge : join (programOrder (ps.map Prod.snd)) rf a b) :
        join I.graph.po I.graph.rf (pos a) (pos b) :=
      edge.elim (fun h ↦ Or.inl (po' h)) (fun h ↦ Or.inr (rf' h))
    induction path with
    | edge edge => exact .edge (step edge)
    | tail _ edge ih => exact .tail ih (step edge)
  constructor
  · intro i loop
    exact safe.1 _ (reach loop)
  · rintro ⟨x, source, middle, read, sw, mw, first, last, rv⟩
    exact safe.2 ⟨x, _, _, _, write' sw, write' mw, reach first, reach last, rf' rv⟩

/-- A well-formed tagged replay always realizes the interpretation used in
the soundness invariant. -/
theorem realizesTaggedRuns {Q : Type} (M : Machine Q T X R) : RealizesTaggedRuns M := by
  intro q ops path rf valid
  let mem : R → Nat × Unit := fun _ ↦ (0, ())
  let ps := positionedEvents 1 mem ops
  have sorted := positionedEvents_increasing 1 mem ops
  have erase : ps.map Prod.snd = taggedEvents () ops := positionedEvents_forget 1 mem ops
  have valid' : ReadsFrom (ps.map Prod.snd) rf := erase.symm ▸ valid
  let store (k : Nat) (a : R) := (snapshot 1 mem ops k a).1
  let I := interpretationOf ps sorted store rf valid'
  refine ⟨I, ?_, ?_⟩
  · exact realizes_from I (observation ps) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun h k ↦ ⟨_, h, k, rfl⟩) (interpretationOf_read 1 mem ops store rf valid')
      1 mem ops (fun h ↦ (observation_iff ps sorted).mpr h) (fun _ _ ↦ rfl)
  · rw [← erase]
    exact ⟨interpretationOf_projects ps sorted store rf valid'⟩

/-- Soundness of the revised rule system for all initialized register machines. -/
theorem sound {Q : Type} (M : Machine Q T X R) :
    (∀ (A : Type) (zero : A), M.ModelsWRA zero) → ¬ Unsafe M :=
  fun safe flag ↦ sound_of_realizesTaggedRuns (realizesTaggedRuns M) flag safe

end RA.Algorithm2
