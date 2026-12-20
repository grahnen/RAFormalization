import RAFormalization.WraSpec
import RAFormalization.WraOrigins

/-! Register origins and existence of execution graphs in Section 3.2. -/

namespace RA

variable {Q T X R A : Type} [DecidableEq R]

/-- Every initialized run admits a source for each read. -/
def MatchingOrigins (M : Machine Q T X R) : Prop :=
  ¬ ReadsInitialOrigin M ∧ ¬ MismatchUnsafe M

/-- Every tagged initialized run admits a reads-from relation. -/
def ValidGraphs (M : Machine Q T X R) : Prop :=
  ∀ (A : Type) (zero : A) {q xs}, Path M M.initial xs q →
    ∃ rf, ReadsFrom (taggedEvents zero xs) rf

/-- Control reachability by an initialized prefix. -/
def Reachable (M : Machine Q T X R) (q : Q) : Prop :=
  ∃ ops : List (Input T X R Unit), Path M M.initial ops q

omit [DecidableEq R] in
theorem Reachable.step {M : Machine Q T X R} {q s op}
    (reachable : Reachable M q) (edge : M.edge q op s) : Reachable M s := by
  obtain ⟨pre, path⟩ := reachable
  exact ⟨pre ++ [(op, ())], path.append (.cons edge (.nil _))⟩

/-- A read can select any earlier matching write. -/
def Supported (es : List (Event T X A)) : Prop :=
  ∀ (j : Nat) r, es[j]? = some r → r.kind = .read →
    ∃ i, i < j ∧ ∃ w ∈ es[i]?, w.kind = .write ∧ w.var = r.var ∧ w.value = r.value

theorem Supported.snoc {es : List (Event T X A)} (good : Supported es)
    (e : Event T X A)
    (source : e.kind = .read → ∃ w ∈ es, w.kind = .write ∧ w.var = e.var ∧ w.value = e.value) :
    Supported (es ++ [e]) := by
  intro j r atRead kind
  by_cases lt : j < es.length
  · rw [List.getElem?_append_left lt] at atRead
    obtain ⟨i, earlier, h⟩ := good j r atRead kind
    exact ⟨i, earlier, by rw [List.getElem?_append_left (Nat.lt_trans earlier lt)]; exact h⟩
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atRead
  simp at bound
  have eq : j = es.length := by omega
  subst j
  rw [List.getElem?_concat_length] at atRead
  cases atRead
  obtain ⟨w, mem, rest⟩ := source kind
  obtain ⟨i, atWrite⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp atWrite
  exact ⟨i, hi, w, by rw [List.getElem?_append_left hi]; exact atWrite, rest⟩

theorem Supported.graph {es : List (Event T X A)} (good : Supported es) :
    ∃ rf, ReadsFrom es rf := by
  let source (i j : Nat) := i < j ∧ ∃ w ∈ es[i]?, ∃ r ∈ es[j]?,
    w.kind = .write ∧ r.kind = .read ∧ w.var = r.var ∧ w.value = r.value
  let rf : Rel := fun i j ↦ ∃ h : ∃ k, source k j, i = Classical.choose h
  refine ⟨rf, ?_, ?_⟩
  · rintro i j ⟨h, rfl⟩
    exact Classical.choose_spec h
  · intro j r found kind
    obtain ⟨i, before, w, hw, wk, var, value⟩ := good j r found kind
    have h : ∃ k, source k j := ⟨i, before, w, hw, r, found, wk, kind, var, value⟩
    refine ⟨Classical.choose h, ⟨h, rfl⟩, ?_⟩
    rintro k ⟨_, eq⟩
    exact eq

/-- Registers live for x at this cut already hold a value written on x. -/
private def Supplied (M : Machine Q T X R) (q : Q) (mem : R → A) (es : List (Event T X A)) :=
  ∀ a x, Live M q a x → ∃ w ∈ es, w.kind = .write ∧ w.var = x ∧ w.value = mem a

private theorem supported_path {M : Machine Q T X R} (ok : MatchingOrigins M)
    {q s : Q} {xs : List (Input T X R A)} (path : Path M q xs s)
    (reach : Reachable M q) (mem : R → A) (es : List (Event T X A))
    (good : Supported es) (given : Supplied M q mem es) :
    Supported (es ++ events mem xs) := by
  induction path generalizing mem es with
  | nil => simpa [events] using good
  | @cons q s u op v tail edge _ ih =>
    have next := reach.step edge
    cases op with
    | read t x a =>
      let e : Event T X A := ⟨.read, t, x, mem a⟩
      have good' := good.snoc e (fun _ ↦ given a x (.read edge))
      rw [show events mem ((.read t x a, v) :: tail) = [e] ++ events mem tail from rfl,
          ← List.append_assoc]
      apply ih next mem _ good'
      intro b y live
      obtain ⟨w, hw, rest⟩ := given b y (.back edge rfl live)
      exact ⟨w, List.mem_append_left _ hw, rest⟩
    | copy dst src =>
      apply ih next (update mem dst (mem src)) es good
      intro b y live
      have pred := given (copyRegister dst src b) y (.back edge rfl live)
      by_cases eq : b = dst <;> simpa [copyRegister, update, eq] using pred
    | write t x a =>
      let e : Event T X A := ⟨.write, t, x, v⟩
      have good' := good.snoc e (by intro h; cases h)
      rw [show events mem ((.write t x a, v) :: tail) =
            [e] ++ events (update mem a v) tail from rfl, ← List.append_assoc]
      apply ih next (update mem a v) _ good'
      intro b y live
      by_cases eq : b = a
      · subst b
        obtain ⟨pre, before⟩ := reach
        have same : x = y := Classical.byContradiction fun ne ↦
          ok.2 ⟨pre, q, s, t, x, a, y, before, edge, ne, live⟩
        exact ⟨e, by simp, rfl, same, by simp [update, e]⟩
      · obtain ⟨w, hw, wk, var, val⟩ := given b y (.back edge (by simp [predecessor, eq]) live)
        exact ⟨w, List.mem_append_left _ hw, wk, var, by simp [update, eq, val]⟩

theorem MatchingOrigins.validGraphs {M : Machine Q T X R} (ok : MatchingOrigins M) :
    ValidGraphs M := by
  intro A zero q xs path
  have h := supported_path ok (path.tag 1) ⟨[], .nil _⟩ (fun _ ↦ (0, zero)) []
    (by simp [Supported]) (fun a x live ↦ False.elim (ok.1 ⟨a, x, live⟩))
  exact Supported.graph (by simpa [taggedEvents] using h)

/-- An initial origin gives tag zero, but every matching write has a positive tag. -/
theorem ValidGraphs.noInitialOrigin {M : Machine Q T X R} (good : ValidGraphs M) :
    ¬ ReadsInitialOrigin M := by
  intro bad
  obtain ⟨xs, q, s, t, x, a, path, read, unwritten⟩ := (initialOrigin_iff M).mp bad
  obtain ⟨b, originEq⟩ := Option.isSome_iff_exists.mp unwritten
  let mem : R → Nat × Unit := fun _ ↦ (0, ())
  let ops := xs ++ [(.read t x a, ())]
  let es := events mem (tag 1 xs)
  let r : Event T X (Nat × Unit) := ⟨.read, t, x, (0, ())⟩
  have erase : (tag 1 xs).map Prod.fst = xs.map Prod.fst := by
    have h := congrArg (List.map Prod.fst) (tag_forget 1 xs)
    simpa [List.map_map, Function.comp_def] using h
  have init : replay mem (tag 1 xs) a = (0, ()) :=
    replay_origin_some mem ((origin_eq_of_operations erase a).trans originEq)
  have eq : taggedEvents () ops = es ++ [r] := by
    change events mem (tag 1 (xs ++ _)) = _
    rw [tag_append, events_append]
    simp only [tag, events, init]
    rfl
  have atRead : (taggedEvents () ops)[es.length]? = some r := by
    rw [eq, List.getElem?_concat_length]
  obtain ⟨rf, valid⟩ := good Unit () (xs := ops) (path.append (.cons read (.nil _)))
  obtain ⟨i, src, _⟩ := valid.2 _ _ atRead rfl
  obtain ⟨_, w, hw, e, he, kind, _, _, value⟩ := valid.1 _ _ src
  have same := Option.some.inj ((Option.mem_def.mp he).symm.trans atRead)
  subst e
  have lower : 1 ≤ w.value.1 := tagged_write_lower mem ops (List.mem_of_getElem? hw) kind
  rw [value] at lower
  exact Nat.not_lt_zero 0 lower

theorem ValidGraphs.noMismatch {M : Machine Q T X R} (good : ValidGraphs M) :
    ¬ MismatchUnsafe M := by
  intro bad
  obtain ⟨pre, mid, q, s, u, v, t, t', y, x, dst, src, first, write, between,
    read, different, source⟩ := (mismatch_unsafe_iff M).mp bad
  let ops := pre ++ [(.write t y dst, ())] ++ mid ++ [(.read t' x src, ())]
  have path : Path M M.initial ops v :=
    ((first.append (.cons write (.nil s))).append between).append (.cons read (.nil v))
  obtain ⟨rf, valid⟩ := good Unit () path
  let id := 1 + pre.length
  let writeEvent : Event T X (Nat × Unit) := ⟨.write, t, y, (id, ())⟩
  let readEvent : Event T X (Nat × Unit) := ⟨.read, t', x, (id, ())⟩
  have unfoldOps : ops = pre ++ (.write t y dst, ()) :: (mid ++ [(.read t' x src, ())]) := by
    simp [ops, List.append_assoc]
  have opsTags : (tag (id + 1) mid).map Prod.fst = mid.map Prod.fst := by
    have erased := congrArg (List.map Prod.fst) (tag_forget (id + 1) mid)
    simpa [List.map_map, Function.comp_def] using erased
  have value (mem : R → Nat × Unit) :
      replay (update mem dst (id, ())) (tag (id + 1) mid) src = (id, ()) :=
    replay_written_value_of_origin mem (id, ()) opsTags source
  have graphEvents :
      ∃ p m, taggedEvents () ops = p ++ writeEvent :: (m ++ [readEvent]) := by
    unfold taggedEvents
    rw [unfoldOps, tag_append]
    change ∃ p m, events (fun _ ↦ (0, ()))
      (tag 1 pre ++ (.write t y dst, id, ()) ::
        tag (id + 1) (mid ++ [(.read t' x src, ())])) = p ++ writeEvent :: (m ++ [readEvent])
    rw [events_append]
    simp only [events, execute, tag_append]
    rw [events_append]
    simp only [tag, events, value]
    exact ⟨_, _, rfl⟩
  obtain ⟨p, m, listEq⟩ := graphEvents
  have writeAt : (taggedEvents () ops)[p.length]? = some writeEvent := by
    rw [listEq, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have readAt : (taggedEvents () ops)[p.length + 1 + m.length]? = some readEvent := by
    rw [listEq, List.getElem?_append_right (by omega)]
    have index : p.length + 1 + m.length - p.length = m.length + 1 := by omega
    rw [index]
    simp
  have edge : rf p.length (p.length + 1 + m.length) :=
    (tagged_rf_iff _ ops 1 valid writeAt readAt rfl rfl).mpr rfl
  obtain ⟨_, actualWrite, hw, actualRead, hr, _, _, sameVar, _⟩ := valid.1 _ _ edge
  have ew := Option.some.inj (writeAt.symm.trans (Option.mem_def.mp hw))
  have er := Option.some.inj (readAt.symm.trans (Option.mem_def.mp hr))
  rw [← ew, ← er] at sameVar
  exact different sameVar

theorem validGraphs_iff_matchingOrigins {M : Machine Q T X R} :
    ValidGraphs M ↔ MatchingOrigins M :=
  ⟨fun h ↦ ⟨h.noInitialOrigin, h.noMismatch⟩, MatchingOrigins.validGraphs⟩

/-- Existence of an ordered WRA witness in a tagged initialized run. -/
def HasWraWitness (M : Machine Q T X R) : Prop :=
  ∃ (B : Type) (z : B) (q : Q) (xs : List (Input T X R B)) (rf : Rel),
    Path M M.initial xs q ∧ ReadsFrom (taggedEvents z xs) rf ∧
      BadWitness (taggedEvents z xs) rf

/-- The semantic decomposition used in Section 3: initialized runs have
reads-from graphs, and their tagged graphs have no forbidden witness. -/
theorem Machine.modelsWRA_iff_run_conditions (M : Machine Q T X R)
    (zero : A) (fresh : Unbounded A) :
    M.ModelsWRA zero ↔ MatchingOrigins M ∧ ¬ HasWraWitness M := by
  rw [M.modelsWRA_iff_all zero fresh, M.modelsAllWRA_iff_tagged]
  constructor
  · intro safe
    have valid : ValidGraphs M := by
      intro B z q xs path
      obtain ⟨rf, readsFrom, _⟩ := safe B z path
      exact ⟨rf, readsFrom⟩
    refine ⟨validGraphs_iff_matchingOrigins.mp valid, ?_⟩
    rintro ⟨B, z, q, xs, rf, path, readsFrom, witness⟩
    have excludesWitness := (M.noTaggedWitness_iff z (valid B z)).mp (safe B z)
    exact excludesWitness ⟨q, xs, rf, path, readsFrom, witness⟩
  · rintro ⟨origin, noWitness⟩ B z
    have valid : ∀ {q xs}, Path M M.initial xs q → ∃ rf, ReadsFrom (taggedEvents z xs) rf :=
      origin.validGraphs B z
    apply (M.noTaggedWitness_iff z valid).mpr
    rintro ⟨q, xs, rf, path, readsFrom, witness⟩
    exact noWitness ⟨B, z, q, xs, rf, path, readsFrom, witness⟩

end RA
