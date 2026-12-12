import RAFormalization.Algorithm2
import RAFormalization.RevisedWra

/-! A path-indexed presentation of the revised rules. This makes the suffix
shared by all obligations in one saturation derivation explicit. -/

namespace RA.Algorithm2

variable {Q T X R : Type} [DecidableEq R]

structure Summary (T R : Type) where
  status : Status
  target : R
  cursor : Cursor T R

/-- The local effect of scanning one operation backward. Each constructor is
a non-seed Figure 11 rule or one of the revised link rules. -/
inductive Scan : Op T X R → X → Summary T R → Summary T R → Prop
  | differentRead :
      x ≠ y → a ≠ b → status ≠ .link →
      Scan (.read t y b) x ⟨status, a, .thread t⟩ ⟨status, a, .register b⟩
  | differentWrite :
      x ≠ y → a ≠ b → status ≠ .link →
      Scan (.write t y b) x ⟨status, a, .register b⟩ ⟨status, a, .thread t⟩
  | intermediate :
      a ≠ b → (cursor = .thread t ∨ cursor = .register b) →
      Scan (.write t x b) x ⟨status, a, cursor⟩ ⟨.hidden, a, .thread t⟩
  | pending :
      a ≠ b → status ≠ .link →
      Scan (.read t x b) x ⟨status, a, .thread t⟩ ⟨.hidden, a, .register b⟩
  | sameSource :
      Scan (.read t x a) x ⟨.hidden, a, .thread t⟩ ⟨.hidden, a, .register a⟩
  | followLink :
      a ≠ b →
      Scan (.read t x b) x ⟨.hidden, a, .thread t⟩ ⟨.link, a, .register b⟩
  | readTransparent :
      Scan (.read t y b) x fact fact
  | writeTransparent :
      a ≠ b → cursor ≠ .register b →
      Scan (.write t y b) x ⟨status, a, cursor⟩ ⟨status, a, cursor⟩
  | copyThread :
      Scan (.copy dst src) x ⟨status, a, .thread t⟩
        ⟨status, copyRegister dst src a, .thread t⟩
  | copyRegister :
      (status = .link ∨ a = b ∨ copyRegister dst src a ≠ copyRegister dst src b) →
      Scan (.copy dst src) x ⟨status, a, .register b⟩
        ⟨status, copyRegister dst src a, .register (copyRegister dst src b)⟩

/-- A rule derivation indexed by the concrete control suffix it selects. -/
inductive ScanRun (M : Machine Q T X R) :
    Q → List (Input T X R Unit) → Q → X → Summary T R → Prop
  | seed :
      M.edge q (.read t x a) s →
      ScanRun M q [(.read t x a, ())] s x ⟨.visible, a, .thread t⟩
  | step :
      M.edge q op s → Scan op x after before → ScanRun M s ops finish x after →
      ScanRun M q ((op, ()) :: ops) finish x before

theorem ScanRun.path {M : Machine Q T X R} {q ops finish x fact}
    (run : ScanRun M q ops finish x fact) : Path M q ops finish := by
  induction run with
  | seed edge => exact .cons edge (.nil _)
  | step edge _ _ ih => exact .cons edge ih

theorem Scan.fact {M : Machine Q T X R} {q s op x after before}
    (scan : Scan op x after before) (edge : M.edge q op s)
    (fact : Fact M s after.status after.target after.cursor x) :
    Fact M q before.status before.target before.cursor x := by
  cases scan with
  | differentRead diff ne phase => exact .differentRead edge diff ne phase fact
  | differentWrite diff ne phase => exact .differentWrite edge diff ne phase fact
  | intermediate ne cursor => exact .intermediate edge ne cursor fact
  | pending ne phase => exact .pending edge ne phase fact
  | sameSource => exact .sameSource edge fact
  | followLink ne => exact .followLink edge ne fact
  | readTransparent => exact .readTransparent edge fact
  | writeTransparent ne safe => exact .writeTransparent edge ne safe fact
  | copyThread => exact .copyThread edge fact
  | copyRegister allowed => exact .copyRegister edge allowed fact

theorem ScanRun.fact {M : Machine Q T X R} {q ops finish x fact}
    (run : ScanRun M q ops finish x fact) : Fact M q fact.status fact.target fact.cursor x := by
  induction run with
  | seed edge => exact .seed edge
  | step edge scan _ ih => exact scan.fact edge ih

/-- Every propagation step rewinds the first register along its actual store
dependency. In particular a write to the tracked register cannot be skipped. -/
theorem Scan.target_predecessor {op : Op T X R} {x after before}
    (scan : Scan op x after before) : predecessor op after.target = some before.target := by
  cases scan with
  | differentRead => rfl
  | differentWrite _ ne _ => simp [predecessor, ne]
  | intermediate ne _ => simp [predecessor, ne]
  | pending => rfl
  | sameSource => rfl
  | followLink => rfl
  | readTransparent => rfl
  | writeTransparent ne _ => simp [predecessor, ne]
  | copyThread => rfl
  | copyRegister => rfl

/-- The final read is in the very suffix used by the derivation. Its source
register is traced back to the first register of the summary. -/
theorem ScanRun.target {M : Machine Q T X R} {q ops finish x fact}
    (run : ScanRun M q ops finish x fact) :
    ∃ (body : List (Input T X R Unit)), ∃ t a,
      ops = body ++ [(.read t x a, ())] ∧ origin body a = some fact.target := by
  induction run with
  | seed _ => exact ⟨[], _, _, rfl, rfl⟩
  | step edge scan _ ih =>
    obtain ⟨body, t, a, rfl, orig⟩ := ih
    exact ⟨_ :: body, t, a, rfl, by
      simpa [origin, orig] using scan.target_predecessor⟩

/-- A register cursor has a selected read in the same suffix as the final
read. Before that selected read, the register's value follows the cursor. -/
theorem ScanRun.cursor {M : Machine Q T X R} {q ops finish x fact}
    (run : ScanRun M q ops finish x fact) :
    ∀ {b}, fact.cursor = .register b →
      ∃ (prefixOps suffixOps : List (Input T X R Unit)), ∃ t y a,
        ops = prefixOps ++ (.read t y a, ()) :: suffixOps ∧ origin prefixOps a = some b := by
  induction run with
  | seed _ =>
    intro _ eq
    cases eq
  | @step q op s x after before ops finish edge scan later ih =>
    cases scan with
    | differentRead =>
      rintro _ ⟨⟩
      exact ⟨[], ops, _, _, _, rfl, rfl⟩
    | differentWrite =>
      intro _ eq
      cases eq
    | intermediate =>
      intro _ eq
      cases eq
    | pending =>
      rintro _ ⟨⟩
      exact ⟨[], ops, _, _, _, rfl, rfl⟩
    | sameSource =>
      rintro _ ⟨⟩
      exact ⟨[], ops, _, _, _, rfl, rfl⟩
    | followLink =>
      rintro _ ⟨⟩
      exact ⟨[], ops, _, _, _, rfl, rfl⟩
    | readTransparent =>
      intro b eq
      obtain ⟨pre, post, t, y, a, rfl, orig⟩ := ih eq
      exact ⟨_ :: pre, post, t, y, a, rfl, by simp [origin, orig, predecessor]⟩
    | writeTransparent ne safe =>
      rintro b ⟨⟩
      obtain ⟨pre, post, t, y, a, rfl, orig⟩ := ih rfl
      have registerNe : b ≠ _ := fun eq ↦ safe (congrArg Cursor.register eq)
      exact ⟨_ :: pre, post, t, y, a, rfl, by simp [origin, orig, predecessor, registerNe]⟩
    | copyThread =>
      intro _ eq
      cases eq
    | copyRegister =>
      rintro _ ⟨⟩
      obtain ⟨pre, post, t, y, a, rfl, orig⟩ := ih rfl
      exact ⟨_ :: pre, post, t, y, a, rfl, by simp [origin, orig, predecessor, copyRegister]⟩

/-- Rule derivability is equivalent to scanning a single control suffix. -/
theorem fact_iff_scanRun {M : Machine Q T X R} {q status a cursor x} :
    Fact M q status a cursor x ↔
      ∃ ops finish, ScanRun M q ops finish x ⟨status, a, cursor⟩ := by
  constructor
  · intro fact
    induction fact with
    | seed edge => exact ⟨_, _, .seed edge⟩
    | differentRead edge diff ne phase _ ih =>
      obtain ⟨_, _, run⟩ := ih
      exact ⟨_, _, .step edge (.differentRead diff ne phase) run⟩
    | differentWrite edge diff ne phase _ ih =>
      obtain ⟨_, _, run⟩ := ih
      exact ⟨_, _, .step edge (.differentWrite diff ne phase) run⟩
    | intermediate edge ne cursor _ ih =>
      obtain ⟨_, _, run⟩ := ih
      exact ⟨_, _, .step edge (.intermediate ne cursor) run⟩
    | pending edge ne phase _ ih =>
      obtain ⟨_, _, run⟩ := ih
      exact ⟨_, _, .step edge (.pending ne phase) run⟩
    | sameSource edge _ ih =>
      obtain ⟨_, _, run⟩ := ih
      exact ⟨_, _, .step edge .sameSource run⟩
    | followLink edge ne _ ih =>
      obtain ⟨_, _, run⟩ := ih
      exact ⟨_, _, .step edge (.followLink ne) run⟩
    | readTransparent edge _ ih =>
      obtain ⟨_, _, run⟩ := ih
      exact ⟨_, _, .step edge .readTransparent run⟩
    | writeTransparent edge ne safe _ ih =>
      obtain ⟨_, _, run⟩ := ih
      exact ⟨_, _, .step edge (.writeTransparent ne safe) run⟩
    | copyThread edge _ ih =>
      obtain ⟨_, _, run⟩ := ih
      exact ⟨_, _, .step edge .copyThread run⟩
    | copyRegister edge allowed _ ih =>
      obtain ⟨_, _, run⟩ := ih
      exact ⟨_, _, .step edge (.copyRegister allowed) run⟩
  · rintro ⟨_, _, run⟩
    exact run.fact

/-- Control reachability by an initialized prefix. -/
def Reachable (M : Machine Q T X R) (q : Q) : Prop :=
  ∃ ops : List (Input T X R Unit), Path M M.initial ops q

omit [DecidableEq R] in
theorem Reachable.step {M : Machine Q T X R} {q s op}
    (reachable : Reachable M q) (edge : M.edge q op s) : Reachable M s := by
  obtain ⟨pre, path⟩ := reachable
  exact ⟨pre ++ [(op, ())], path.append (.cons edge (.nil _))⟩

def WritesOn (ops : List (Input T X R Unit)) (x : X) : Prop :=
  ∃ t dst, (.write t x dst, ()) ∈ ops

omit [DecidableEq R] in
private theorem WritesOn.cons {op : Input T X R Unit} {ops : List (Input T X R Unit)}
    {x : X} (hw : WritesOn ops x) : WritesOn (op :: ops) x := by
  obtain ⟨t, dst, mem⟩ := hw
  exact ⟨t, dst, List.mem_cons_of_mem _ mem⟩

/-- An unresolved same-variable read can create a hidden fact without
having encountered the intermediate write. Its two registers are distinct. -/
def PendingRead (M : Machine Q T X R) (q : Q) (x : X) (fact : Summary T R) : Prop :=
  fact.status = .hidden ∧ ∃ b, fact.cursor = .register b ∧ fact.target ≠ b ∧ Live M q b x

/-- After mismatch preprocessing, every nonvisible summary has already
scanned an intermediate write or still has a pending same-variable read.
This is a provenance invariant, separate from the happens-before invariants. -/
theorem ScanRun.intermediate_or_pending {M : Machine Q T X R} {q ops finish x fact}
    (run : ScanRun M q ops finish x fact) (reachable : Reachable M q)
    (safe : ¬ MismatchUnsafe M) (active : fact.status ≠ .visible) :
    WritesOn ops x ∨ PendingRead M q x fact := by
  induction run with
  | seed _ => exact False.elim (active rfl)
  | @step q op s x after before ops finish edge scan later ih =>
    have next := reachable.step edge
    cases scan with
    | differentRead _ _ _ =>
      rcases ih next active with written | ⟨_, _, impossible, _, _⟩
      · exact Or.inl written.cons
      · cases impossible
    | differentWrite diff _ _ =>
      rcases ih next active with written | ⟨_, _, eq, _, live⟩
      · exact Or.inl written.cons
      · cases eq
        obtain ⟨pre, path⟩ := reachable
        exact False.elim (safe ⟨pre, _, _, _, _, _, _, path, edge, Ne.symm diff, live⟩)
    | intermediate =>
      exact Or.inl ⟨_, _, List.mem_cons_self⟩
    | pending ne _ =>
      exact Or.inr ⟨rfl, _, rfl, ne, .read edge⟩
    | sameSource =>
      rcases ih next (by intro impossible; cases impossible) with written | ⟨_, _, impossible, _, _⟩
      · exact Or.inl written.cons
      · cases impossible
    | followLink _ =>
      rcases ih next (by intro impossible; cases impossible) with written | ⟨_, _, impossible, _, _⟩
      · exact Or.inl written.cons
      · cases impossible
    | readTransparent =>
      rcases ih next active with written | ⟨phase, b, eq, ne, live⟩
      · exact Or.inl written.cons
      · exact Or.inr ⟨phase, b, eq, ne, .back edge rfl live⟩
    | writeTransparent _ keep =>
      rcases ih next active with written | ⟨phase, b, eq, ne, live⟩
      · exact Or.inl written.cons
      · have bne : b ≠ _ := fun equal ↦ keep (eq.trans (congrArg Cursor.register equal))
        exact Or.inr ⟨phase, b, eq, ne, .back edge (by simp [predecessor, bne]) live⟩
    | copyThread =>
      rcases ih next active with written | ⟨_, _, impossible, _, _⟩
      · exact Or.inl written.cons
      · cases impossible
    | copyRegister allowed =>
      rcases ih next active with written | ⟨phase, b, eq, ne, live⟩
      · exact Or.inl written.cons
      · cases eq
        rcases allowed with link | same | different
        · cases phase.symm.trans link
        · exact False.elim (ne same)
        · exact Or.inr ⟨phase, _, rfl, different, .back edge rfl live⟩

/-- The failure premise always has a distinct later write in its selected
suffix once mismatch preprocessing has passed. -/
theorem unsafe_intermediate {M : Machine Q T X R} (safe : ¬ MismatchUnsafe M)
    (flag : Unsafe M) :
    ∃ (pre ops : List (Input T X R Unit)), ∃ q s finish t x a fact,
      Path M M.initial pre q ∧ M.edge q (.write t x a) s ∧
      ScanRun M s ops finish x fact ∧ fact.target = a ∧ WritesOn ops x := by
  obtain ⟨pre, q, s, t, x, a, path, write, facts⟩ := flag
  have reach : Reachable M s := Reachable.step ⟨pre, path⟩ write
  rcases facts with thread | register | link
  · obtain ⟨ops, finish, run⟩ := fact_iff_scanRun.mp thread
    refine ⟨pre, ops, q, s, finish, t, x, a, _, path, write, run, rfl, ?_⟩
    rcases run.intermediate_or_pending reach safe (by intro impossible; cases impossible) with
      written | ⟨_, _, impossible, _, _⟩
    · exact written
    · cases impossible
  · obtain ⟨ops, finish, run⟩ := fact_iff_scanRun.mp register
    refine ⟨pre, ops, q, s, finish, t, x, a, _, path, write, run, rfl, ?_⟩
    rcases run.intermediate_or_pending reach safe (by intro impossible; cases impossible) with
      written | ⟨_, _, eq, ne, _⟩
    · exact written
    · cases eq
      exact False.elim (ne rfl)
  · obtain ⟨ops, finish, run⟩ := fact_iff_scanRun.mp link
    refine ⟨pre, ops, q, s, finish, t, x, a, _, path, write, run, rfl, ?_⟩
    rcases run.intermediate_or_pending reach safe (by intro impossible; cases impossible) with written | ⟨phase, _⟩
    · exact written
    · cases phase

/-- The three visible events of the reported pattern occur in order on a
single initialized run. The two happens-before edges still require a
proof about the selected thread and register continuations. -/
theorem unsafe_ordered_operations {M : Machine Q T X R} (safe : ¬ MismatchUnsafe M)
    (flag : Unsafe M) :
    ∃ (pre beforeMiddle afterMiddle : List (Input T X R Unit)),
      ∃ finish sourceThread middleThread readThread x sourceReg middleReg readReg,
        Path M M.initial
          (pre ++ (.write sourceThread x sourceReg, ()) ::
            ((beforeMiddle ++ (.write middleThread x middleReg, ()) :: afterMiddle) ++
            [(.read readThread x readReg, ())])) finish ∧
        origin (beforeMiddle ++ (.write middleThread x middleReg, ()) :: afterMiddle) readReg =
          some sourceReg := by
  obtain ⟨pre, ops, q, s, finish, t, x, a, fact, path, write, run, target, hw⟩ :=
    unsafe_intermediate safe flag
  obtain ⟨body, readThread, readReg, eq, source⟩ := run.target
  obtain ⟨middleThread, middleReg, member⟩ := hw
  rw [eq, List.mem_append] at member
  have middleInBody : (.write middleThread x middleReg, ()) ∈ body := by
    rcases member with inBody | inFinal
    · exact inBody
    · simp at inFinal
  obtain ⟨beforeMiddle, afterMiddle, bodyEq⟩ := List.append_of_mem middleInBody
  have all := path.append (.cons (v := ()) write run.path)
  rw [eq, bodyEq] at all
  rw [bodyEq, target] at source
  exact ⟨pre, beforeMiddle, afterMiddle, finish, t, middleThread, readThread, x, a,
    middleReg, readReg, all, source⟩

/-- The tagged-graph preprocessing hypothesis rules out an operational
variable mismatch. This discharges the premise of the intermediate-write invariant. -/
theorem Preprocessed.noMismatch {M : Machine Q T X R} (good : Preprocessed M) :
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
    reported_payload_at_target mem (id, ()) opsTags source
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

end RA.Algorithm2
