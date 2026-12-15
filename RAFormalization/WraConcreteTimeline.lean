import RAFormalization.WraTimeline

/-! Construct the completeness timeline from the machine's concrete replay. -/

namespace RA.Algorithm2

variable {Q T X R A : Type} [DecidableEq R]

omit [DecidableEq R] in
theorem tag_take (n k : Nat) (ops : List (Input T X R A)) :
    (tag n ops).take k = tag n (ops.take k) := by
  induction ops generalizing n k with
  | nil => simp [tag]
  | cons step tail ih =>
    rcases step with ⟨op, value⟩
    cases k with
    | zero => rfl
    | succ k => simp [tag, ih]

theorem snapshot_slice (n k l : Nat) (mem : R → Nat × A)
    (ops : List (Input T X R A)) :
    snapshot n mem ops (n + k + l) =
      replay (snapshot n mem ops (n + k)) (tag (n + k) ((ops.drop k).take l)) := by
  induction ops generalizing n k mem with
  | nil => simp [snapshot, replay, tag]
  | cons step tail ih =>
    cases k with
    | zero =>
      simp only [Nat.add_zero, snapshot_at, List.drop_zero]
      unfold snapshot
      rw [show n + l - n = l by omega, tag_take]
    | succ k =>
      rw [snapshot_step n _ mem step tail (by omega), snapshot_step n _ mem step tail (by omega)]
      simp only [List.drop_succ_cons]
      rw [show n + k.succ = n + 1 + k by omega]
      exact
        ih (n + 1) k (execute mem (step.1, n, step.2))

theorem replay_tag_bound (n : Nat) (mem : R → Nat × A)
    (ops : List (Input T X R A)) (bound : ∀ a, (mem a).1 < n) :
    ∀ a, (replay mem (tag n ops) a).1 < n + ops.length := by
  induction ops generalizing n mem with
  | nil => simpa [replay, tag] using bound
  | cons step tail ih =>
    rcases step with ⟨op, value⟩
    let next := execute mem (op, n, value)
    have nextBound : ∀ a, (next a).1 < n + 1 := by
      intro a
      have old (b : R) := bound b
      cases op with
      | write _ _ dst =>
        by_cases h : a = dst
        · simp [next, execute, update, h]
        · simpa [next, execute, update, h] using Nat.lt_trans (old a) (Nat.lt_succ_self n)
      | read => exact Nat.lt_trans (old a) (Nat.lt_succ_self _)
      | copy dst src =>
        by_cases h : a = dst
        · simpa [next, execute, update, h] using Nat.lt_trans (old src) (Nat.lt_succ_self n)
        · simpa [next, execute, update, h] using Nat.lt_trans (old a) (Nat.lt_succ_self n)
    intro a
    have result := ih (n + 1) next nextBound a
    change (replay next (tag (n + 1) tail) a).1 < n + (tail.length + 1)
    omega

theorem snapshot_older (n cut : Nat) (mem : R → Nat × A)
    (ops : List (Input T X R A)) (after : n ≤ cut) (bound : ∀ a, (mem a).1 < n) :
    ∀ a, (snapshot n mem ops cut a).1 < cut := by
  intro a
  unfold snapshot
  rw [tag_take]
  have old := replay_tag_bound n mem (ops.take (cut - n)) bound a
  rw [List.length_take] at old
  exact Nat.lt_of_lt_of_le old (by have := Nat.min_le_left (cut - n) ops.length; omega)

omit [DecidableEq R] in
private theorem controlStates {M : Machine Q T X R} {q f : Q} {ops : List (Input T X R A)}
    (path : Path M q ops f) :
    ∃ state : Nat → Q, state 0 = q ∧
      (∀ {i step}, ops[i]? = some step → M.edge (state i) step.1 (state (i + 1))) ∧
      (∀ i j, i ≤ j → Path M (state i) ((ops.drop i).take (j - i)) (state j)) := by
  induction path with
  | nil q =>
    exact ⟨fun _ ↦ q, rfl, by intro i step no; simp at no,
      by intro i j _; simpa using Path.nil (M := M) (A := A) q⟩
  | @cons q s f op value ops edge _ ih =>
    obtain ⟨tailState, starts, tailEdge, tailPath⟩ := ih
    let state : Nat → Q | 0 => q | i + 1 => tailState i
    refine ⟨state, rfl, ?_, ?_⟩
    · intro i step lookup
      cases i with
      | zero =>
        have same : (op, value) = step := Option.some.inj lookup
        subst step
        simpa [state, starts] using edge
      | succ i => exact tailEdge lookup
    · intro i j order
      cases i with
      | zero =>
        cases j with
        | zero => exact .nil _
        | succ j =>
          have continued := tailPath 0 j (Nat.zero_le _)
          simpa [state, starts] using Path.cons (v := value) edge
            (show Path M s (ops.take j) (tailState j) from by simpa [starts] using continued)
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          simpa [state] using tailPath i j (by omega)

private def emit (n : Nat) (mem : R → Nat × A) :
    Input T X R A → Option (Event T X (Nat × A))
  | (.write t x _, payload) => some ⟨.write, t, x, (n, payload)⟩
  | (.read t x a, _) => some ⟨.read, t, x, mem a⟩
  | (.copy .., _) => none

private theorem positionedEvent_operation (n : Nat) (mem : R → Nat × A)
    (ops : List (Input T X R A)) {i : Nat} {event : Event T X (Nat × A)}
    (member : (i, event) ∈ positionedEvents n mem ops) :
    ∃ (k : Nat) (step : Input T X R A), i = n + k ∧ ops[k]? = some step ∧
      emit i (snapshot n mem ops i) step = some event := by
  induction ops generalizing n mem with
  | nil => simp [positionedEvents] at member
  | cons step tail ih =>
    rcases step with ⟨op, payload⟩
    have later (found : (i, event) ∈ positionedEvents (n + 1)
        (execute mem (op, n, payload)) tail) : _ := ih _ _ found
    have lift (found : (i, event) ∈ positionedEvents (n + 1)
        (execute mem (op, n, payload)) tail) :
        ∃ (k : Nat) (next : Input T X R A), i = n + k ∧ ((op, payload) :: tail)[k]? = some next ∧
          emit i (snapshot n mem ((op, payload) :: tail) i) next = some event := by
      obtain ⟨k, next, eq, lookup, emitted⟩ := later found
      refine ⟨k + 1, next, by omega, lookup, ?_⟩
      rwa [snapshot_step n i mem (op, payload) tail (by omega)]
    cases op with
    | copy dst src => exact lift member
    | write t x a =>
      rcases List.mem_cons.mp member with head | tailMember
      · cases head
        exact ⟨0, _, by omega, rfl, rfl⟩
      · exact lift tailMember
    | read t x a =>
      rcases List.mem_cons.mp member with head | tailMember
      · cases head
        refine ⟨0, _, by omega, rfl, ?_⟩
        rw [snapshot_at]
        rfl
      · exact lift tailMember

private def operationAt (ops : List (Input T X R A)) (i : Nat) : Option (Op T X R) :=
  if i = 0 then none else ops[i - 1]?.map Prod.fst

omit [DecidableEq R] in
private theorem operationAt_lookup {ops : List (Input T X R A)} {i : Nat}
    {op : Op T X R} (found : operationAt ops i = some op) :
    0 < i ∧ ∃ step, ops[i - 1]? = some step ∧ step.1 = op := by
  unfold operationAt at found
  split at found <;> simp_all <;> omega

private theorem Interpretation.Realizes.at_index {I : Interpretation T X R}
    {n k : Nat} {ops : List (Input T X R A)} {step : Input T X R A}
    (realizes : I.Realizes n ops) (lookup : ops[k]? = some step) :
    I.At (n + k) step.1 := by
  induction ops generalizing n k with
  | nil => simp at lookup
  | cons head tail ih =>
    cases k with
    | zero =>
      have same : head = step := Option.some.inj lookup
      subst step
      exact realizes.1
    | succ k =>
      have h := ih (n := n + 1) (k := k) realizes.2 lookup
      rwa [show n + k.succ = n + 1 + k by omega]

private theorem label_operation (zero : A) (ops : List (Input T X R A)) {i : Nat}
    {e : Event T X (Nat × A)}
    (label : observation (positionedEvents 1 (fun _ ↦ (0, zero)) ops) i = some e) :
    ∃ op, operationAt ops i = some op ∧
      match op with
      | .write t x _ => e.kind = .write ∧ e.thread = t ∧ e.var = x ∧ e.value.1 = i
      | .read t x src => e.kind = .read ∧ e.thread = t ∧ e.var = x ∧
          e.value.1 = (snapshot 1 (fun _ ↦ (0, zero)) ops i src).1
      | .copy .. => False := by
  have sorted := positionedEvents_increasing 1 (fun _ ↦ (0, zero)) ops
  have member := (observation_iff _ sorted).mp label
  obtain ⟨k, ⟨op, payload⟩, eq, lookup, emitted⟩ := positionedEvent_operation _ _ _ member
  have opLookup : operationAt ops i = some op := by
    unfold operationAt
    rw [if_neg (by omega), show i - 1 = k by omega, lookup]
    rfl
  refine ⟨op, opLookup, ?_⟩
  cases op with
  | write t x dst =>
    change some (⟨.write, t, x, (i, payload)⟩ : Event T X (Nat × A)) = some e at emitted
    cases emitted
    exact ⟨rfl, rfl, rfl, rfl⟩
  | read t x src =>
    change some (⟨.read, t, x, snapshot 1 (fun _ ↦ (0, zero)) ops i src⟩ :
      Event T X (Nat × A)) = some e at emitted
    cases emitted
    exact ⟨rfl, rfl, rfl, rfl⟩
  | copy dst src => cases emitted

/-- Every well-formed tagged execution has the concrete control timeline
required by the completeness proof. -/
theorem concrete_timeline {M : Machine Q T X R} {q : Q} (zero : A)
    {ops : List (Input T X R A)} (path : Path M M.initial ops q)
    {rf : Rel} (valid : ReadsFrom (taggedEvents zero ops) rf) :
    ∃ I : Interpretation T X R, Nonempty (Timeline M I) ∧
      (I.graph.WRA I.writeOn → (traceGraph (taggedEvents zero ops) rf).WRA
        (writeOn (taggedEvents zero ops))) := by
  let mem : R → Nat × A := fun _ ↦ (0, zero)
  let ps := positionedEvents 1 mem ops
  have sorted := positionedEvents_increasing 1 mem ops
  have erase : ps.map Prod.snd = taggedEvents zero ops := positionedEvents_forget 1 mem ops
  have valid' : ReadsFrom (ps.map Prod.snd) rf := erase.symm ▸ valid
  let store (i : Nat) (a : R) := (snapshot 1 mem ops i a).1
  let I := interpretationOf ps sorted store rf valid'
  obtain ⟨control, start, controlEdge, interval⟩ := controlStates path
  have realizes : I.Realizes 1 ops := by
    exact realizes_from I (observation ps) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun h k ↦ ⟨_, h, k, rfl⟩) (interpretationOf_read 1 mem ops store rf valid')
      1 mem ops (fun h ↦ (observation_iff ps sorted).mpr h) (fun _ _ ↦ rfl)
  have fromPosition {i : Nat} (h : HasPosition ps i) :
      ∃ e, observation ps i = some e := by
    obtain ⟨j, e, lookup⟩ := h
    exact ⟨e, (observation_iff ps sorted).mpr (List.mem_of_getElem? lookup)⟩
  have lookupLabel {i : Nat} {e : Event T X (Nat × A)}
      (h : observation ps i = some e) :
      ps[eventIndex ps i]? = some (i, e) :=
    label_index ps sorted ((observation_iff ps sorted).mp h)
  have uniquePos {i j : Nat} (hi : HasPosition ps i) (hj : HasPosition ps j)
      (eq : eventIndex ps i = eventIndex ps j) : i = j := by
    obtain ⟨e, he⟩ := fromPosition hi
    obtain ⟨f, hf⟩ := fromPosition hj
    have a := lookupLabel he
    have b := lookupLabel hf
    rw [eq] at a
    exact congrArg Prod.fst (Option.some.inj (a.symm.trans b))
  have observedOp {i : Nat} {e : Event T X (Nat × A)}
      (seen : observation ps i = some e) := label_operation zero ops seen
  refine ⟨I, ⟨{
    state := fun i ↦ control (i - 1)
    operation := operationAt ops
    reachable := ?_
    positive := fun found ↦ (operationAt_lookup found).1
    uniqueRF := ?_
    edge := ?_
    interprets := ?_
    older := fun hi ↦ snapshot_older 1 _ mem ops hi (by simp [mem])
    gap := ?_
    poised := ?_
    readFrom := ?_
    write := ?_
    read := ?_
    threaded := ?_
  }⟩, ?_⟩
  · intro i op found
    have pre := interval 0 (i - 1) (Nat.zero_le _)
    exact ⟨(ops.take (i - 1)).map (fun step ↦ (step.1, ())),
      by simpa [start] using pre.mapValues (fun _ ↦ ())⟩
  · rintro a b r ⟨ha, _, ar⟩ ⟨hb, _, br⟩
    obtain ⟨_, _, _, e, he, _, read, _, _⟩ := valid'.1 _ _ ar
    obtain ⟨source, _, unique⟩ := valid'.2 _ _ (Option.mem_def.mp he) read
    exact uniquePos ha hb ((unique _ ar).trans (unique _ br).symm)
  · intro i op found
    obtain ⟨positive, step, lookup, eq⟩ := operationAt_lookup found
    rw [← eq, show i + 1 - 1 = (i - 1) + 1 by omega]
    exact controlEdge lookup
  · intro i op found
    obtain ⟨positive, step, lookup, eq⟩ := operationAt_lookup found
    rw [← eq, show i = 1 + (i - 1) by omega]
    exact realizes.at_index lookup
  · intro i j positive order
    let gap := (ops.drop (i - 1)).take (j - i)
    refine ⟨gap.map (fun step ↦ (step.1, ())), ?_, ?_⟩
    · have segment := interval (i - 1) (j - 1) (by omega)
      rw [show j - 1 - (i - 1) = j - i by omega] at segment
      exact segment.mapValues (fun _ ↦ ())
    · intro a older
      have both := snapshot_slice 1 (i - 1) (j - i) mem ops
      rw [show 1 + (i - 1) = i by omega, show i + (j - i) = j by omega] at both
      have eq := congrFun both a
      change (snapshot 1 mem ops j a).1 < i at older
      rw [eq] at older
      obtain ⟨b, origin, read⟩ := older_tag_rewinds _ _ _ _ older
      have sameOps : (gap.map (fun step ↦ (step.1, ()))).map Prod.fst = gap.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      have sameOrigin := origin_eq_of_operations sameOps a
      exact ⟨b, sameOrigin.trans origin, congrArg Prod.fst (read.trans eq.symm)⟩
  · rintro i j ⟨hi, hj, edge⟩
    obtain ⟨e, ei⟩ := fromPosition hi
    obtain ⟨f, fj⟩ := fromPosition hj
    obtain ⟨order, wi, hwi, wj, hwj, threadEq⟩ := edge
    have ie := Option.some.inj ((observedIndex ps sorted ei).symm.trans (Option.mem_def.mp hwi))
    have je := Option.some.inj ((observedIndex ps sorted fj).symm.trans (Option.mem_def.mp hwj))
    subst wi
    subst wj
    have follows := index_order ps sorted (lookupLabel ei) (lookupLabel fj) order
    exact ⟨e.thread, by simp [I, interpretationOf, ei], by
      simp [I, interpretationOf, fj, threadEq], follows⟩
  · rintro i j ⟨hi, hj, edge⟩
    obtain ⟨e, ei⟩ := fromPosition hi
    obtain ⟨f, fj⟩ := fromPosition hj
    obtain ⟨order, w, hw, r, hr, wk, rk, sameVar, sameVal⟩ := valid'.1 _ _ edge
    have eqw := Option.some.inj ((observedIndex ps sorted ei).symm.trans (Option.mem_def.mp hw))
    have eqr := Option.some.inj ((observedIndex ps sorted fj).symm.trans (Option.mem_def.mp hr))
    subst w
    subst r
    obtain ⟨op, lookup, information⟩ := observedOp ei
    obtain ⟨op', lookup', information'⟩ := observedOp fj
    cases op with
    | copy => exact False.elim information
    | read =>
      exact False.elim (by have no := wk.symm.trans information.1; cases no)
    | write t y b =>
      cases op' with
      | copy => exact False.elim information'
      | write =>
        exact False.elim (by have no := rk.symm.trans information'.1; cases no)
      | read t' y' src =>
        have var : y = y' := information.2.2.1.symm.trans (sameVar.trans information'.2.2.1)
        subst y'
        have sourceTag : I.store j src = i :=
          information'.2.2.2.symm.trans ((congrArg Prod.fst sameVal).symm.trans information.2.2.2)
        exact ⟨t, t', y, b, src, lookup, lookup', sourceTag,
          index_order ps sorted (lookupLabel ei) (lookupLabel fj) order⟩
  · rintro i x ⟨e, seen, wk, var⟩
    obtain ⟨op, lookup, info⟩ := observedOp seen
    cases op with
    | copy => exact False.elim info
    | read => exact False.elim (by have no := wk.symm.trans info.1; cases no)
    | write t y b =>
      have eq := var.symm.trans info.2.2.1
      subst y
      exact ⟨t, b, lookup⟩
  · intro i x isRead
    change ((observation ps i).bind
      (fun e ↦ if e.kind = .read then some e.var else none)) = some x at isRead
    cases seen : observation ps i with
    | none => simp [seen] at isRead
    | some e =>
      obtain ⟨op, lookup, info⟩ := observedOp seen
      cases op with
      | copy => exact False.elim info
      | write => simp [seen, info.1] at isRead
      | read t y b =>
        have var : e.var = x := by simpa [seen, info.1] using isRead
        have eq := var.symm.trans info.2.2.1
        subst y
        exact ⟨t, b, lookup⟩
  · intro i t onThread
    change (observation ps i).map Event.thread = some t at onThread
    cases seen : observation ps i with
    | none => simp [seen] at onThread
    | some e =>
      have threadEq : e.thread = t := by simpa [seen] using onThread
      obtain ⟨op, lookup, info⟩ := observedOp seen
      cases op with
      | copy => exact False.elim info
      | write thread x b =>
        have eq := threadEq.symm.trans info.2.1
        subst thread
        exact Or.inl ⟨x, b, lookup⟩
      | read thread x b =>
        have eq := threadEq.symm.trans info.2.1
        subst thread
        exact Or.inr ⟨x, b, lookup⟩
  · intro safe
    rw [← erase]
    exact interpretationOf_reflectsWRA ps sorted store rf valid' safe

/-- Completeness: every violating tagged run is detected by the revised rules. -/
theorem unsafe_of_witness (M : Machine Q T X R) (witness : HasWitness M) : Unsafe M := by
  obtain ⟨A, zero, q, ops, rf, path, valid, bad⟩ := witness
  obtain ⟨I, ⟨timeline⟩, reflects⟩ := concrete_timeline zero path valid
  apply timeline.complete
  intro safe
  obtain ⟨x, source, middle, read, _, _, sw, mw, first, last, rv⟩ := bad
  exact (reflects safe).2 ⟨x, source, middle, read, sw, mw, first, last, rv⟩

/-- Proposition 3.9 for the revised single-tuple WRA saturation rules.
Successful preprocessing supplies a well-formed graph for each tagged run. -/
theorem correct (M : Machine Q T X R) : CorrectAll M := by
  intro valid
  constructor
  · exact sound M
  · intro noFlag
    apply M.modelsAllWRA_iff_tagged.mpr
    intro A zero
    apply (M.noTaggedWitness_iff zero (valid A zero)).mpr
    rintro ⟨q, ops, rf, path, wellFormed, bad⟩
    exact noFlag (unsafe_of_witness M ⟨A, zero, q, ops, rf, path, wellFormed, bad⟩)

/-- Expanded statement of the verified equivalence, with both endpoints named. -/
theorem modelsWRA_iff_no_unsafe (M : Machine Q T X R) (valid : ValidGraphs M) :
    (∀ (A : Type) (zero : A), M.ModelsWRA zero) ↔ ¬ Unsafe M :=
  correct M valid

end RA.Algorithm2
