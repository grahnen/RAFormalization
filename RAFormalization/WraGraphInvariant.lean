import RAFormalization.WraDerivation

/-! Graph interpretation of a backward cursor at a cut of a concrete run. -/

namespace RA.Algorithm2

variable {T X R : Type} [DecidableEq R]

/-- Event indices are transition positions. Silent transitions have no thread. -/
structure Interpretation (T X R : Type) where
  graph : Graph X
  thread : Nat → Option T
  readVar : Nat → Option X
  writeOn : X → Nat → Prop
  store : Nat → R → Nat
  programEdge : ∀ {i j t}, i < j → thread i = some t → thread j = some t → graph.po i j
  readVariable : ∀ {i j x}, writeOn x i → graph.rf i j → readVar j = some x

namespace Interpretation

variable (I : Interpretation T X R)

def To (i j : Nat) : Prop := i = j ∨ I.graph.hb i j

omit [DecidableEq R] in
theorem To.prepend {I : Interpretation T X R} {a b c : Nat}
    (last : I.To b c) (first : I.graph.hb a b) : I.graph.hb a c :=
  last.elim (fun eq ↦ eq ▸ first) (fun path ↦ first.trans path)

def Following (cut : Nat) (cursor : Cursor T R) (anchor : Nat) : Prop :=
  cut ≤ anchor ∧ match cursor with
    | .thread t => I.thread anchor = some t
    | .register b => I.graph.rf (I.store cut b) anchor

def Reaches (cut : Nat) (cursor : Cursor T R) (goal : Nat) : Prop :=
  ∃ anchor, I.Following cut cursor anchor ∧ I.To anchor goal

def At (cut : Nat) : Op T X R → Prop
  | .write t x b =>
      I.thread cut = some t ∧ I.writeOn x cut ∧
        I.store (cut + 1) = update (I.store cut) b cut
  | .read t x b =>
      I.thread cut = some t ∧ I.readVar cut = some x ∧
        I.graph.rf (I.store cut b) cut ∧ I.store (cut + 1) = I.store cut
  | .copy dst src =>
      I.store (cut + 1) = update (I.store cut) dst (I.store cut src)

omit [DecidableEq R] in
theorem reaches_thread_step {cut goal : Nat} {t : T}
    (path : I.Reaches (cut + 1) (.thread t) goal) (thisThread : I.thread cut = some t) :
    I.graph.hb cut goal := by
  obtain ⟨event, ⟨later, sameThread⟩, rest⟩ := path
  exact rest.prepend (.edge (.inl (I.programEdge (by omega) thisThread sameThread)))

omit [DecidableEq R] in
theorem reaches_register_step {cut goal : Nat} {b : R}
    (path : I.Reaches (cut + 1) (.register b) goal) (written : I.store (cut + 1) b = cut) :
    I.graph.hb cut goal := by
  obtain ⟨event, ⟨_, rf⟩, rest⟩ := path
  change I.graph.rf (I.store (cut + 1) b) event at rf
  rw [written] at rf
  exact rest.prepend (.edge (.inr rf))

omit [DecidableEq R] in
theorem reaches_stays {cut goal : Nat} {cursor : Cursor T R}
    (path : I.Reaches (cut + 1) cursor goal)
    (store : ∀ b, cursor = .register b → I.store (cut + 1) b = I.store cut b) :
    I.Reaches cut cursor goal := by
  obtain ⟨event, ⟨later, follows⟩, rest⟩ := path
  refine ⟨event, ⟨by omega, ?_⟩, rest⟩
  cases cursor with
  | thread t => exact follows
  | register b =>
    change I.graph.rf (I.store (cut + 1) b) event at follows
    rw [store b rfl] at follows
    exact follows

theorem reaches_rewind_copy {cut goal : Nat} {b dst src : R}
    (path : I.Reaches (cut + 1) (.register b) goal)
    (copy : I.At cut (.copy dst src)) :
    I.Reaches cut (.register (copyRegister dst src b)) goal := by
  obtain ⟨event, ⟨later, follows⟩, rest⟩ := path
  change I.graph.rf (I.store (cut + 1) b) event at follows
  change I.store (cut + 1) = update (I.store cut) dst (I.store cut src) at copy
  have reg : I.store (cut + 1) b = I.store cut (copyRegister dst src b) := by
    rw [copy]
    by_cases same : b = dst <;> simp [copyRegister, update, same]
  rw [reg] at follows
  exact ⟨event, ⟨by omega, follows⟩, rest⟩

/-- After the intermediate write has been found, a cursor leads to that
write, which in turn happens before the final read. -/
def Committed (cut : Nat) (cursor : Cursor T R) (x : X) (finalRead : Nat) : Prop :=
  ∃ middle, cut ≤ middle ∧ I.writeOn x middle ∧ I.Reaches cut cursor middle ∧
    I.graph.hb middle finalRead

/-- Rule 5 can retain an earlier x read while its own source is unresolved. -/
def Tentative (cut : Nat) (b : R) (x : X) (finalRead : Nat) : Prop :=
  ∃ read, cut ≤ read ∧ I.readVar read = some x ∧ I.graph.rf (I.store cut b) read ∧
    I.To read finalRead

def Means (cut : Nat) (summary : Summary T R) (x : X) (finalRead : Nat) : Prop :=
  match summary.status with
  | .visible => I.Reaches cut summary.cursor finalRead
  | .link => I.Committed cut summary.cursor x finalRead
  | .hidden => I.Committed cut summary.cursor x finalRead ∨
      ∃ b, summary.cursor = .register b ∧ summary.target ≠ b ∧
        I.Tentative cut b x finalRead

omit [DecidableEq R] in
theorem Committed.reaches_final {I : Interpretation T X R} {cut finalRead : Nat}
    {cursor : Cursor T R} {x : X} (sem : I.Committed cut cursor x finalRead) :
    I.Reaches cut cursor finalRead := by
  obtain ⟨middle, _, _, ⟨anchor, follows, toMiddle⟩, last⟩ := sem
  refine ⟨anchor, follows, Or.inr ?_⟩
  rcases toMiddle with eq | first
  · exact eq ▸ last
  · exact first.trans last

omit [DecidableEq R] in
theorem Means.reaches_final {I : Interpretation T X R} {cut finalRead : Nat}
    {summary : Summary T R} {x : X} (sem : I.Means cut summary x finalRead) :
    I.Reaches cut summary.cursor finalRead := by
  cases summary with
  | mk status target cursor =>
    cases status with
    | visible => exact sem
    | link => exact Committed.reaches_final sem
    | hidden =>
      rcases sem with known | ⟨b, rfl, _, e, after, _, rf, rest⟩
      · exact known.reaches_final
      · exact ⟨e, ⟨after, rf⟩, rest⟩

/-- A committed thread fact can add an earlier read as the first edge of
the selected path, even when its source is known only through a copy. -/
theorem committed_read_step {cut finalRead : Nat} {t : T} {x : X} {b : R}
    (step : I.At cut (.read t x b))
    (sem : I.Committed (cut + 1) (.thread t) x finalRead) :
    I.Committed cut (.register b) x finalRead := by
  obtain ⟨middle, later, write, reaches, last⟩ := sem
  exact ⟨middle, by omega, write,
    ⟨cut, ⟨Nat.le_refl _, step.2.2.1⟩, Or.inr (I.reaches_thread_step reaches step.1)⟩, last⟩


private theorem read_reaches {cut goal : Nat} {t : T} {y : X} {b : R}
    (step : I.At cut (.read t y b)) (path : I.Reaches (cut + 1) (.thread t) goal) :
    I.Reaches cut (.register b) goal :=
  ⟨cut, ⟨Nat.le_refl _, step.2.2.1⟩, Or.inr (I.reaches_thread_step path step.1)⟩

private theorem write_reaches {cut goal : Nat} {t : T} {y : X} {b : R}
    (step : I.At cut (.write t y b)) (path : I.Reaches (cut + 1) (.register b) goal) :
    I.Reaches cut (.thread t) goal := by
  have written : I.store (cut + 1) b = cut := by rw [step.2.2]; simp [update]
  exact ⟨cut, ⟨Nat.le_refl _, step.1⟩, Or.inr (I.reaches_register_step path written)⟩

omit [DecidableEq R] in
private theorem committed_map {cut middleCut finalRead : Nat} {x : X}
    {after before : Cursor T R}
    (bound : cut ≤ middleCut)
    (rebase : ∀ {g}, I.Reaches middleCut after g → I.Reaches cut before g)
    (sem : I.Committed middleCut after x finalRead) :
    I.Committed cut before x finalRead := by
  obtain ⟨middle, later, write, reaches, last⟩ := sem
  exact ⟨middle, Nat.le_trans bound later, write, rebase reaches, last⟩

omit [DecidableEq R] in
private theorem means_stays {cut finalRead : Nat} {summary : Summary T R} {x : X}
    (sem : I.Means (cut + 1) summary x finalRead)
    (store : ∀ b, summary.cursor = .register b → I.store (cut + 1) b = I.store cut b) :
    I.Means cut summary x finalRead := by
  rcases summary with ⟨status, target, cursor⟩
  cases status with
  | visible => exact I.reaches_stays sem store
  | link => exact I.committed_map (Nat.le_succ cut) (fun h ↦ I.reaches_stays h store) sem
  | hidden =>
    rcases sem with known | ⟨b, eq, distinct, read, later, var, rf, path⟩
    · exact Or.inl (I.committed_map (Nat.le_succ cut) (fun h ↦ I.reaches_stays h store) known)
    · rw [store b eq] at rf
      exact Or.inr ⟨b, eq, distinct, read, by omega, var, rf, path⟩

/-- Each backward rule preserves its graph meaning on an interpreted step.
The pending and established cases differ precisely when a copy merges registers. -/
theorem scan_sound {cut finalRead : Nat} {op : Op T X R} {x : X} {after before}
    (scan : Scan op x after before) (step : I.At cut op)
    (sem : I.Means (cut + 1) after x finalRead) :
    I.Means cut before x finalRead := by
  cases scan with
  | @differentRead x y a b status t diff ne phase =>
    cases status with
    | visible => exact I.read_reaches step sem
    | hidden =>
      rcases sem with known | ⟨_, impossible, _⟩
      · exact Or.inl (I.committed_map (Nat.le_succ cut) (I.read_reaches step) known)
      · cases impossible
    | link => exact False.elim (phase rfl)
  | @differentWrite x y a b status t diff ne phase =>
    cases status with
    | visible => exact I.write_reaches step sem
    | hidden =>
      rcases sem with known | ⟨reg, equal, _, read, _, readVar, rf, _⟩
      · exact Or.inl (I.committed_map (Nat.le_succ cut) (I.write_reaches step) known)
      · cases equal
        have written : I.store (cut + 1) b = cut := by rw [step.2.2]; simp [update]
        rw [written] at rf
        exact False.elim (diff (Option.some.inj (readVar.symm.trans (I.readVariable step.2.1 rf))))
    | link => exact False.elim (phase rfl)
  | @intermediate a b cursor t status x ne how =>
    have path := Means.reaches_final sem
    have reaches : I.graph.hb cut finalRead := by
      rcases how with rfl | rfl
      · exact I.reaches_thread_step path step.1
      · have written : I.store (cut + 1) b = cut := by rw [step.2.2]; simp [update]
        exact I.reaches_register_step path written
    exact Or.inl ⟨cut, Nat.le_refl _, step.2.1, ⟨cut, ⟨Nat.le_refl _, step.1⟩, Or.inl rfl⟩,
      reaches⟩
  | pending ne _ =>
    have path := Means.reaches_final sem
    exact Or.inr ⟨_, rfl, ne, cut, Nat.le_refl _, step.2.1, step.2.2.1,
      Or.inr (I.reaches_thread_step path step.1)⟩
  | sameSource =>
    rcases sem with known | ⟨_, impossible, _⟩
    · exact Or.inl (I.committed_read_step step known)
    · cases impossible
  | followLink _ =>
    rcases sem with known | ⟨_, impossible, _⟩
    · exact I.committed_read_step step known
    · cases impossible
  | readTransparent =>
    exact I.means_stays sem (fun b _ ↦ congrFun step.2.2.2 b)
  | writeTransparent _ safe =>
    apply I.means_stays sem
    intro reg equal
    have ne : reg ≠ _ := fun eq ↦ safe (equal.trans (congrArg Cursor.register eq))
    rw [step.2.2]
    simp [update, ne]
  | copyThread =>
    rename_i dst src status a t
    cases status with
    | visible => exact I.reaches_stays sem (by intro b impossible; cases impossible)
    | link =>
      exact I.committed_map (Nat.le_succ cut)
        (fun h ↦ I.reaches_stays h (by intro b impossible; cases impossible)) sem
    | hidden =>
      rcases sem with known | ⟨_, impossible, _⟩
      · exact Or.inl (I.committed_map (Nat.le_succ cut)
          (fun h ↦ I.reaches_stays h (by intro b impossible; cases impossible)) known)
      · cases impossible
  | copyRegister allowed =>
    rename_i status a b dst src
    cases status with
    | visible => exact I.reaches_rewind_copy sem step
    | link => exact I.committed_map (Nat.le_succ cut) (fun h ↦ I.reaches_rewind_copy h step) sem
    | hidden =>
      rcases sem with known | ⟨reg, equal, distinct, read, later, readVar, rf, path⟩
      · exact Or.inl (I.committed_map (Nat.le_succ cut) (fun h ↦ I.reaches_rewind_copy h step) known)
      · cases equal
        rcases allowed with impossible | impossible | different
        · cases impossible
        · exact False.elim (distinct impossible)
        · change I.store (cut + 1) = update (I.store cut) dst (I.store cut src) at step
          have reg : I.store (cut + 1) b = I.store cut (copyRegister dst src b) := by
            rw [step]
            by_cases same : b = dst <;> simp [copyRegister, update, same]
          rw [reg] at rf
          exact Or.inr ⟨_, rfl, different, read, by omega, readVar, rf, path⟩


/-- The indexed graph and store interpret a consecutive list of operations. -/
def Realizes {A : Type} (I : Interpretation T X R) (cut : Nat) : List (Input T X R A) → Prop
  | [] => True
  | (op, _) :: tail => I.At cut op ∧ Realizes I (cut + 1) tail

theorem scan_store {cut : Nat} {op : Op T X R} {x : X} {after before}
    (scan : Scan op x after before) (step : I.At cut op) :
    I.store (cut + 1) after.target = I.store cut before.target := by
  have pred := scan.target_predecessor
  cases op with
  | read thread x reg =>
    change some after.target = some before.target at pred
    rw [step.2.2.2, Option.some.inj pred]
  | write thread x dst =>
    rw [step.2.2]
    by_cases eq : after.target = dst
    · simp [predecessor, eq] at pred
    · have targets : after.target = before.target := by simpa [predecessor, eq] using pred
      rw [← targets]
      simp [update, eq]
  | copy dst src =>
    change I.store (cut + 1) = update (I.store cut) dst (I.store cut src) at step
    have target : copyRegister dst src after.target = before.target := by
      exact Option.some.inj pred
    rw [step, ← target]
    by_cases eq : after.target = dst <;> simp [copyRegister, update, eq]

/-- All facts in the derivation have their graph meaning on the selected
suffix, and its final read takes the value of the tracked register. -/
theorem scanRun_sound {Q : Type} {M : Machine Q T X R} {q ops finish x fact}
    (run : ScanRun M q ops finish x fact) (cut : Nat) (realized : I.Realizes cut ops) :
    ∃ finalRead, cut ≤ finalRead ∧ I.readVar finalRead = some x ∧
      I.graph.rf (I.store cut fact.target) finalRead ∧ I.Means cut fact x finalRead := by
  induction run generalizing cut with
  | seed edge =>
    obtain ⟨read, _⟩ := realized
    exact ⟨cut, Nat.le_refl _, read.2.1, read.2.2.1,
      ⟨cut, ⟨Nat.le_refl _, read.1⟩, Or.inl rfl⟩⟩
  | step edge scan _ ih =>
    obtain ⟨step, tail⟩ := realized
    obtain ⟨fin, later, read, source, sem⟩ := ih (cut + 1) tail
    rw [I.scan_store scan step] at source
    exact ⟨fin, by omega, read, source, I.scan_sound scan step sem⟩

/-- Soundness of a complete backward scan on an interpreted run suffix,
including the write at which Algorithm 2 signals failure. -/
theorem rejecting_scan_violates {Q : Type} {M : Machine Q T X R}
    {q ops finish x} {fact : Summary T R} {cut : Nat} {t : T} {a : R}
    (run : ScanRun M q ops finish x fact) (realized : I.Realizes (cut + 1) ops)
    (write : I.At cut (.write t x a)) (target : fact.target = a)
    (reject : (fact.status = .hidden ∧
      (fact.cursor = .thread t ∨ fact.cursor = .register a)) ∨
      (fact.status = .link ∧ fact.cursor = .register a)) :
    ¬ I.graph.WRA I.writeOn := by
  obtain ⟨fin, _, _, source, meaning⟩ := I.scanRun_sound run (cut + 1) realized
  have stored : I.store (cut + 1) a = cut := by rw [write.2.2]; simp [update]
  rw [target, stored] at source
  have committed : I.Committed (cut + 1) fact.cursor x fin := by
    rcases reject with ⟨hidden, whereTo⟩ | ⟨link, _⟩
    · unfold Means at meaning
      rw [hidden] at meaning
      rcases meaning with established | ⟨reg, eq, ne, _⟩
      · exact established
      · rcases whereTo with isThread | isRegister
        · rw [isThread] at eq
          cases eq
        · rw [isRegister] at eq
          cases eq
          exact False.elim (ne target)
    · unfold Means at meaning
      rw [link] at meaning
      exact meaning
  obtain ⟨middle, _, midWrite, via, last⟩ := committed
  have first : I.graph.hb cut middle := by
    rcases reject with ⟨_, isThread | isRegister⟩ | ⟨_, isRegister⟩
    · rw [isThread] at via
      exact I.reaches_thread_step via write.1
    · rw [isRegister] at via
      exact I.reaches_register_step via stored
    · rw [isRegister] at via
      exact I.reaches_register_step via stored
  exact fun good ↦ good.2 ⟨x, cut, middle, fin, write.2.1, midWrite, first, last, source⟩


theorem realizes_append {cut : Nat} {prefixOps suffixOps : List (Input T X R Unit)} :
    I.Realizes cut (prefixOps ++ suffixOps) ↔
      I.Realizes cut prefixOps ∧ I.Realizes (cut + prefixOps.length) suffixOps := by
  induction prefixOps generalizing cut with
  | nil => simp [Realizes]
  | cons step tail ih =>
    rcases step with ⟨op, payload⟩
    simp only [List.cons_append, Realizes, ih, List.length_cons]
    rw [show cut + (tail.length + 1) = cut + 1 + tail.length by omega]
    exact and_assoc.symm

/-- A map can forget silent transition positions as long as it transports
program order, reads-from, and the labeling of write events. -/
structure Projects (es : List (Event T X A)) (rf : Rel) where
  eventIndex : Nat → Nat
  po : ∀ {i j}, I.graph.po i j → (traceGraph es rf).po (eventIndex i) (eventIndex j)
  readsFrom : ∀ {i j}, I.graph.rf i j → rf (eventIndex i) (eventIndex j)
  write : ∀ {x i}, I.writeOn x i → RA.writeOn es x (eventIndex i)

omit [DecidableEq R] in
theorem Projects.hb {I : Interpretation T X R} {es : List (Event T X A)} {rf : Rel}
    (map : I.Projects es rf) {i j : Nat} (path : I.graph.hb i j) :
    (traceGraph es rf).hb (map.eventIndex i) (map.eventIndex j) := by
  have edge {u v : Nat} (h : join I.graph.po I.graph.rf u v) :
      join (traceGraph es rf).po (traceGraph es rf).rf (map.eventIndex u) (map.eventIndex v) :=
    h.elim (fun po ↦ .inl (map.po po)) (fun relation ↦ .inr (map.readsFrom relation))
  induction path with
  | edge step => exact .edge (edge step)
  | tail _ step ih => exact .tail ih (edge step)

omit [DecidableEq R] in
theorem Projects.wra {I : Interpretation T X R} {es : List (Event T X A)} {rf : Rel}
    (map : I.Projects es rf) (safe : (traceGraph es rf).WRA (RA.writeOn es)) :
    I.graph.WRA I.writeOn := by
  constructor
  · intro i loop
    exact safe.1 _ (map.hb loop)
  · rintro ⟨x, w, m, r, hw, hm, first, last, source⟩
    exact safe.2 ⟨x, _, _, _, map.write hw, map.write hm,
      map.hb first, map.hb last, map.readsFrom source⟩

end Interpretation
/-- Bridge from a tagged execution graph to its interpretation at transition
positions. This is a separate obligation about replay and event indexing. -/
def RealizesTaggedRuns {Q : Type} (M : Machine Q T X R) : Prop :=
  ∀ {q} {ops : List (Input T X R Unit)}, Path M M.initial ops q →
    ∀ {rf}, ReadsFrom (taggedEvents () ops) rf →
      ∃ trace : Interpretation T X R,
        trace.Realizes 1 ops ∧ Nonempty (trace.Projects (taggedEvents () ops) rf)

/-- An Unsafe derivation contradicts machine WRA once concrete tagged replay
has been related to the transition-index interpretation. -/
theorem sound_of_realizesTaggedRuns {Q : Type} {M : Machine Q T X R}
    (refinement : RealizesTaggedRuns M) (flag : Unsafe M) :
    ¬ (∀ (A : Type) (zero : A), M.ModelsWRA zero) := by
  intro safe
  obtain ⟨pre, q, s, t, x, a, prefixPath, write, fact⟩ := flag
  have scan : ∃ ops finish, ∃ (summary : Summary T R), ScanRun M s ops finish x summary ∧
      summary.target = a ∧
      ((summary.status = .hidden ∧
        (summary.cursor = .thread t ∨ summary.cursor = .register a)) ∨
        (summary.status = .link ∧ summary.cursor = .register a)) := by
    rcases fact with thread | register | link
    · obtain ⟨ops, finish, run⟩ := fact_iff_scanRun.mp thread
      exact ⟨ops, finish, _, run, rfl, .inl ⟨rfl, .inl rfl⟩⟩
    · obtain ⟨ops, finish, run⟩ := fact_iff_scanRun.mp register
      exact ⟨ops, finish, _, run, rfl, .inl ⟨rfl, .inr rfl⟩⟩
    · obtain ⟨ops, finish, run⟩ := fact_iff_scanRun.mp link
      exact ⟨ops, finish, _, run, rfl, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨ops, finish, summary, run, target, reject⟩ := scan
  have path := prefixPath.append (.cons (v := ()) write run.path)
  obtain ⟨rf, valid, graphSafe⟩ := (M.modelsAllWRA_iff_tagged.mp safe) Unit () path
  obtain ⟨trace, interpreted, ⟨projects⟩⟩ := refinement path valid
  obtain ⟨atWrite, afterWrite⟩ := (trace.realizes_append.mp interpreted).2
  exact trace.rejecting_scan_violates run afterWrite atWrite target reject (projects.wra graphSafe)

end RA.Algorithm2
