import RAFormalization.WraCompletenessRoute

/-! The replay interface used when compiling graph paths to backward scans. -/

namespace RA.Algorithm2

variable {Q T X R : Type} [DecidableEq R]

/-- A labeled timeline with the register history and the original control
state at each cut. The gap law records the provenance of surviving values. -/
structure Timeline (M : Machine Q T X R) (I : Interpretation T X R) where
  state : Nat → Q
  operation : Nat → Option (Op T X R)
  reachable : ∀ {i op}, operation i = some op → Reachable M (state i)
  positive : ∀ {i op}, operation i = some op → 0 < i
  uniqueRF : ∀ {a b r}, I.graph.rf a r → I.graph.rf b r → a = b
  edge : ∀ {i op}, operation i = some op → M.edge (state i) op (state (i + 1))
  interprets : ∀ {i op}, operation i = some op → I.At i op
  older : ∀ {i}, 0 < i → ∀ a, I.store i a < i
  gap : ∀ {i j}, 0 < i → i ≤ j →
    ∃ ops : List (Input T X R Unit), Path M (state i) ops (state j) ∧
      ∀ a, I.store j a < i → ∃ b, origin ops a = some b ∧ I.store i b = I.store j a
  poised : ∀ {i j}, I.graph.po i j →
    ∃ t, I.thread i = some t ∧ I.thread j = some t ∧ i < j
  readFrom : ∀ {i j}, I.graph.rf i j →
    ∃ t t' y b src, operation i = some (.write t y b) ∧
      operation j = some (.read t' y src) ∧ I.store j src = i ∧ i < j
  write : ∀ {i x}, I.writeOn x i → ∃ t b, operation i = some (.write t x b)
  read : ∀ {i x}, I.readVar i = some x → ∃ t b, operation i = some (.read t x b)
  threaded : ∀ {i t}, I.thread i = some t →
    (∃ x b, operation i = some (.write t x b)) ∨ (∃ x b, operation i = some (.read t x b))

namespace Timeline

variable {M : Machine Q T X R} {I : Interpretation T X R} (L : Timeline M I)

def HasScan (cut : Nat) (x : X) (status : Status) (a : R) (cursor : Cursor T R) : Prop :=
  ∃ ops finish, ScanRun M (L.state cut) ops finish x ⟨status, a, cursor⟩

theorem HasScan.step {cut : Nat} {x : X} {op : Op T X R} {after before : Summary T R}
    (edge : L.operation cut = some op) (scan : Scan op x after before)
    (tail : L.HasScan (cut + 1) x after.status after.target after.cursor) :
    L.HasScan cut x before.status before.target before.cursor := by
  obtain ⟨ops, finish, run⟩ := tail
  exact ⟨_, finish, .step (L.edge edge) scan run⟩

/-- A thread cursor retaining an older source can cross an arbitrary gap. -/
theorem thread_gap {i j source : Nat} {x : X} {status : Status} {t : T} {a : R}
    (positive : 0 < i) (order : i ≤ j) (older : source < i)
    (tag : I.store j a = source) (scan : L.HasScan j x status a (.thread t)) :
    ∃ b, I.store i b = source ∧ L.HasScan i x status b (.thread t) := by
  obtain ⟨ops, path, preserves⟩ := L.gap positive order
  obtain ⟨b, orig, store⟩ := preserves a (by rwa [tag])
  obtain ⟨suffixOps, finish, run⟩ := scan
  exact ⟨b, store.trans tag, _, finish, ScanRun.prepend_thread path run orig⟩

/-- Two cursors can cross a gap when their tags survive. Physical equality is
required only for the old same-register rule; links retain their status. -/
theorem register_gap {i j source cursorSource : Nat} {x : X} {status : Status} {a b : R}
    (positive : 0 < i) (order : i ≤ j) (oldTarget : source < i) (oldCursor : cursorSource < i)
    (target : I.store j a = source) (cursor : I.store j b = cursorSource)
    (allow : status = .link ∨ a = b ∨ source ≠ cursorSource)
    (scan : L.HasScan j x status a (.register b)) :
    ∃ a' b', I.store i a' = source ∧ I.store i b' = cursorSource ∧
      L.HasScan i x status a' (.register b') := by
  obtain ⟨ops, path, preserves⟩ := L.gap positive order
  obtain ⟨a', aOrigin, aTag⟩ := preserves a (by rwa [target])
  obtain ⟨b', bOrigin, bTag⟩ := preserves b (by rwa [cursor])
  have guard : status = .link ∨ a = b ∨ a' ≠ b' := by
    rcases allow with link | equal | different
    · exact .inl link
    · exact .inr (.inl equal)
    · exact .inr (.inr (fun eq ↦ different ((aTag.trans target).symm.trans
        (eq ▸ bTag.trans cursor))))
  obtain ⟨suffixOps, finish, run⟩ := scan
  exact ⟨a', b', aTag.trans target, bTag.trans cursor, _, finish,
    ScanRun.prepend_register path run aOrigin bOrigin guard⟩

/-- Immediately after a write, its destination is the only register
containing its fresh transition tag. -/
theorem written_register {i : Nat} {t : T} {x : X} {dst b : R}
    (positive : 0 < i) (op : L.operation i = some (.write t x dst))
    (tag : I.store (i + 1) b = i) : b = dst := by
  have interpreted := (L.interprets op).2.2
  by_cases equal : b = dst
  · exact equal
  · rw [interpreted] at tag
    simp [update, equal] at tag
    have old := L.older positive b
    omega

/-- Whether the selected event is before, at, or after the intermediate write. -/
inductive Region where
  | beforeMiddle
  | middle
  | afterMiddle
  deriving DecidableEq

def Region.afterStatus : Region → Status
  | .beforeMiddle => .hidden
  | .middle | .afterMiddle => .visible

def Region.beforeStatus : Region → Status
  | .beforeMiddle | .middle => .hidden
  | .afterMiddle => .visible

def RegisterMode (region : Region) (x y : X) (status : Status) (target cursor : R) : Prop :=
  match region with
  | .afterMiddle => y ≠ x ∧ status = .visible
  | .middle => y = x ∧ status = .hidden
  | .beforeMiddle => (y ≠ x ∧ status = .hidden) ∨
      (y = x ∧ (status = .link ∨ status = .hidden ∧ target = cursor))

/-- A ready scan at the cut immediately after a selected graph event. -/
def Ready (i source : Nat) (x : X) (region : Region) : Prop :=
  ∃ a, I.store (i + 1) a = source ∧
    ((∃ t, I.thread i = some t ∧ L.HasScan (i + 1) x region.afterStatus a (.thread t)) ∨
      ∃ t y b status, L.operation i = some (.write t y b) ∧
        RegisterMode region x y status a b ∧ L.HasScan (i + 1) x status a (.register b))

private theorem register_unchanged_at_write {i w : Nat} {t : T} {y : X} {a b : R}
    (write : L.operation i = some (.write t y b)) (older : w < i)
    (tag : I.store (i + 1) a = w) : a ≠ b ∧ I.store i a = w := by
  have changed := (L.interprets write).2.2
  rw [changed] at tag
  by_cases eq : a = b
  · simp [update, eq] at tag
    omega
  · exact ⟨eq, by simpa [update, eq] using tag⟩

private theorem preserve_thread_at {i w : Nat} {t : T} {x : X} {phase : Status} {a : R}
    (sameThread : I.thread i = some t) (older : w < i)
    (tag : I.store (i + 1) a = w) (run : L.HasScan (i + 1) x phase a (.thread t)) :
    I.store i a = w ∧ L.HasScan i x phase a (.thread t) := by
  rcases L.threaded sameThread with ⟨y, b, write⟩ | ⟨y, b, read⟩
  · obtain ⟨distinct, before⟩ := L.register_unchanged_at_write write older tag
    exact ⟨before, HasScan.step L write (.writeTransparent distinct
      (by intro impossible; cases impossible)) run⟩
  · have before := tag
    rw [(L.interprets read).2.2.2] at before
    exact ⟨before, HasScan.step L (after := ⟨phase, a, .thread t⟩) read .readTransparent run⟩

/-- A po predecessor can enter a selected event from the event's thread.
At the designated intermediate write the scan crosses into the hidden phase. -/
theorem ready_before_thread {i w : Nat} {x : X} {region : Region} {t : T}
    (ready : L.Ready i w x region) (older : w < i) (thread : I.thread i = some t)
    (middle : region = .middle → I.writeOn x i) :
    ∃ a, I.store i a = w ∧ L.HasScan i x region.beforeStatus a (.thread t) := by
  obtain ⟨a, tag, branch⟩ := ready
  refine ⟨a, ?_⟩
  rcases branch with ⟨t', same, scan⟩ | ⟨t', y, b, status, write, mode, scan⟩
  · have equal : t' = t := Option.some.inj (same.symm.trans thread)
    subst t'
    cases region with
    | beforeMiddle => exact L.preserve_thread_at thread older tag scan
    | afterMiddle => exact L.preserve_thread_at thread older tag scan
    | middle =>
      obtain ⟨t', b, write⟩ := L.write (middle rfl)
      have same := (L.interprets write).1
      have equal : t' = t := Option.some.inj (same.symm.trans thread)
      subst t'
      obtain ⟨different, before⟩ := L.register_unchanged_at_write write older tag
      exact ⟨before, HasScan.step L write (.intermediate different (.inl rfl)) scan⟩
  · have same := (L.interprets write).1
    have equal : t' = t := Option.some.inj (same.symm.trans thread)
    subst t'
    obtain ⟨different, before⟩ := L.register_unchanged_at_write write older tag
    refine ⟨before, ?_⟩
    cases region with
    | afterMiddle =>
      obtain ⟨var, rfl⟩ := mode
      exact HasScan.step L write (.differentWrite (Ne.symm var) different
        (by intro impossible; cases impossible)) scan
    | middle =>
      obtain ⟨rfl, rfl⟩ := mode
      exact HasScan.step L write (.intermediate different (.inr rfl)) scan
    | beforeMiddle =>
      rcases mode with ⟨var, rfl⟩ | ⟨rfl, rfl | ⟨rfl, _⟩⟩
      · exact HasScan.step L write (.differentWrite (Ne.symm var) different
          (by intro impossible; cases impossible)) scan
      · exact HasScan.step L write (.intermediate different (.inr rfl)) scan
      · exact HasScan.step L write (.intermediate different (.inr rfl)) scan

inductive AdjacentRegion : Region → Region → Prop
  | before : AdjacentRegion .beforeMiddle .beforeMiddle
  | enter : AdjacentRegion .beforeMiddle .middle
  | leave : AdjacentRegion .middle .afterMiddle
  | after : AdjacentRegion .afterMiddle .afterMiddle

theorem ready_of_po {i j w : Nat} {x : X} {before after : Region}
    (ready : L.Ready j w x after) (adjacent : AdjacentRegion before after)
    (edge : I.graph.po i j) (notEarlier : w ≤ i)
    (isMiddle : after = .middle → I.writeOn x j) :
    L.Ready i w x before := by
  obtain ⟨t, sourceThread, targetThread, order⟩ := L.poised edge
  obtain ⟨a, tag, scan⟩ := L.ready_before_thread ready (by omega) targetThread isMiddle
  obtain ⟨b, earlier, previous⟩ := L.thread_gap (i := i + 1) (by omega) (by omega)
    (by omega) tag scan
  cases adjacent <;> exact ⟨b, earlier, Or.inl ⟨t, sourceThread, previous⟩⟩

private theorem rf_gap {i j w : Nat} {x y : X} {t : T} {status : Status} {a src b : R}
    (positive : 0 < i) (order : i < j) (notEarlier : w ≤ i)
    (write : L.operation i = some (.write t y b))
    (target : I.store j a = w) (cursor : I.store j src = i)
    (allow : status = .link ∨ a = src ∨ w ≠ i)
    (scan : L.HasScan j x status a (.register src)) :
    ∃ a', I.store (i + 1) a' = w ∧ L.HasScan (i + 1) x status a' (.register b) := by
  obtain ⟨a', b', target', cursor', scan'⟩ := L.register_gap (i := i + 1) (by omega)
    (by omega) (by omega) (by omega) target cursor allow scan
  have eq := L.written_register positive write cursor'
  subst b'
  exact ⟨a', target', scan'⟩

theorem ready_of_rf {i j w : Nat} {x : X} {before after : Region}
    (ready : L.Ready j w x after) (adjacent : AdjacentRegion before after)
    (edge : I.graph.rf i j) (notEarlier : w ≤ i) (positive : 0 < w)
    (source : I.writeOn x w)
    (middleI : before = .middle → I.writeOn x i)
    (middleJ : after = .middle → I.writeOn x j)
    (later : before = .afterMiddle → ¬ I.writeOn x i)
    (pivotLater : before = .middle → w < i) :
    L.Ready i w x before := by
  obtain ⟨t, t', y, b, src, write, read, readerTag, order⟩ := L.readFrom edge
  obtain ⟨a, target, ⟨thread, obs, continuation⟩ | ⟨_, _, _, _, impossible, _⟩⟩ := ready
  · have evalRead := L.interprets read
    have sameThread := Option.some.inj (obs.symm.trans evalRead.1)
    subst thread
    rw [evalRead.2.2.2] at target
    have writeX : y = x → I.writeOn x i := fun same ↦ same ▸ (L.interprets write).2.1
    have neqAtDiffVar (different : y ≠ x) : w ≠ i := by
      intro equal
      obtain ⟨tw, aw, eq⟩ := L.write source
      rw [equal, write] at eq
      cases eq
      exact different rfl
    have neqReg (different : w ≠ i) : a ≠ src := by
      intro equal
      subst a
      exact different (target.symm.trans readerTag)
    cases adjacent with
    | enter =>
      obtain ⟨_, _, impossible⟩ := L.write (middleJ rfl)
      rw [read] at impossible
      cases impossible
    | after =>
      have diff : y ≠ x := fun equal ↦ later rfl (writeX equal)
      have origins := neqAtDiffVar diff
      have scan := HasScan.step L read (.differentRead (Ne.symm diff) (neqReg origins)
        (show Status.visible ≠ .link by intro no; cases no)) continuation
      obtain ⟨a', tag', back⟩ := L.rf_gap (by omega) order notEarlier write
        target readerTag (Or.inr (Or.inr origins)) scan
      exact ⟨a', tag', Or.inr ⟨t, y, b, .visible, write, ⟨diff, rfl⟩, back⟩⟩
    | leave =>
      obtain ⟨tw, aw, middleOp⟩ := L.write (middleI rfl)
      rw [write] at middleOp
      cases middleOp
      have origins : w ≠ i := Nat.ne_of_lt (pivotLater rfl)
      have scan := HasScan.step L read (.pending (neqReg origins)
        (show Status.visible ≠ .link by intro no; cases no)) continuation
      obtain ⟨a', tag', back⟩ := L.rf_gap (by omega) order notEarlier write
        target readerTag (Or.inr (Or.inr origins)) scan
      exact ⟨a', tag', Or.inr ⟨t, x, b, .hidden, write, ⟨rfl, rfl⟩, back⟩⟩
    | before =>
      by_cases equalVar : y = x
      · subst y
        by_cases equalReg : a = src
        · subst src
          have equalTag : w = i := target.symm.trans readerTag
          have scan := HasScan.step L read .sameSource continuation
          obtain ⟨a', tag', back⟩ := L.rf_gap (by omega) order notEarlier write
            target readerTag (Or.inr (Or.inl rfl)) scan
          have equal : a' = b := L.written_register (by omega) write (tag'.trans equalTag)
          exact ⟨a', tag', Or.inr ⟨t, x, b, .hidden, write,
            Or.inr ⟨rfl, Or.inr ⟨rfl, equal⟩⟩, back⟩⟩
        · have scan := HasScan.step L read (.followLink equalReg) continuation
          obtain ⟨a', tag', back⟩ := L.rf_gap (by omega) order notEarlier write
            target readerTag (Or.inl rfl) scan
          exact ⟨a', tag', Or.inr ⟨t, x, b, .link, write,
            Or.inr ⟨rfl, Or.inl rfl⟩, back⟩⟩
      · have origins := neqAtDiffVar equalVar
        have scan := HasScan.step L read (.differentRead (Ne.symm equalVar) (neqReg origins)
          (show Status.hidden ≠ .link by intro no; cases no)) continuation
        obtain ⟨a', tag', back⟩ := L.rf_gap (by omega) order notEarlier write
          target readerTag (Or.inr (Or.inr origins)) scan
        exact ⟨a', tag', Or.inr ⟨t, y, b, .hidden, write,
          Or.inl ⟨equalVar, rfl⟩, back⟩⟩
  · rw [read] at impossible
    cases impossible

theorem ready_of_edge {i j w : Nat} {x : X} {before after : Region}
    (ready : L.Ready j w x after) (adjacent : AdjacentRegion before after)
    (edge : join I.graph.po I.graph.rf i j) (notEarlier : w ≤ i) (positive : 0 < w)
    (source : I.writeOn x w)
    (middleI : before = .middle → I.writeOn x i)
    (middleJ : after = .middle → I.writeOn x j)
    (later : before = .afterMiddle → ¬ I.writeOn x i)
    (pivotLater : before = .middle → w < i) :
    L.Ready i w x before :=
  edge.elim
    (fun po ↦ L.ready_of_po ready adjacent po notEarlier middleJ)
    (fun rf ↦ L.ready_of_rf ready adjacent rf notEarlier positive source middleI middleJ later
      pivotLater)

theorem forward (L : Timeline M I) : Forward (join I.graph.po I.graph.rf) := by
  intro a b edge
  rcases edge with po | rf
  · obtain ⟨_, _, _, lt⟩ := L.poised po
    exact lt
  · obtain ⟨_, _, _, _, _, _, _, _, lt⟩ := L.readFrom rf
    exact lt

private theorem ready_seed {p r w : Nat} {x : X} {region : Region}
    (isTail : region.afterStatus = .visible) (po : I.graph.po p r) (rf : I.graph.rf w r)
    (wx : I.writeOn x w) (earlier : w ≤ p) : L.Ready p w x region := by
  obtain ⟨t, pThread, rThread, order⟩ := L.poised po
  obtain ⟨t', t'', y, dst, src, write, read, tag, _⟩ := L.readFrom rf
  obtain ⟨_, _, wxOp⟩ := L.write wx
  rw [write] at wxOp
  cases wxOp
  have tEq := Option.some.inj ((L.interprets read).1.symm.trans rThread)
  subst t''
  have seeded : L.HasScan r x .visible src (.thread t) := ⟨_, _, .seed (L.edge read)⟩
  obtain ⟨a, store, scan⟩ := L.thread_gap (i := p + 1) (by omega) (by omega) (by omega) tag seeded
  rw [← isTail] at scan
  exact ⟨a, store, Or.inl ⟨t, pThread, scan⟩⟩

private theorem ready_back_tail {w m p : Nat} {x : X}
    (path : UnmarkedInterior (join I.graph.po I.graph.rf) (I.writeOn x) m p)
    (wx : I.writeOn x w) (mw : I.writeOn x m) (order : w < m) (positive : 0 < w)
    (atEnd : L.Ready p w x .afterMiddle) : L.Ready m w x .middle := by
  induction path with
  | edge edge =>
    exact L.ready_of_edge atEnd .leave edge (by omega) positive wx
      (fun _ ↦ mw) (by intro no; cases no) (by intro no; cases no) (fun _ ↦ order)
  | tail prefixPath unmarked edge ih =>
    have lt := prefixPath.reach.forward L.forward
    have previous := L.ready_of_edge atEnd .after edge (by omega) positive wx
      (by intro no; cases no) (by intro no; cases no) (fun _ ↦ unmarked) (by intro no; cases no)
    exact ih mw order previous

private theorem ready_back_before {w i : Nat} {x : X}
    (path : I.graph.hb w i) (wx : I.writeOn x w) (positive : 0 < w)
    (atEnd : L.Ready i w x .beforeMiddle) : L.Ready w w x .beforeMiddle := by
  induction path with
  | edge edge =>
    exact L.ready_of_edge atEnd .before edge (Nat.le_refl _) positive wx
      (by intro no; cases no) (by intro no; cases no) (by intro no; cases no) (by intro no; cases no)
  | tail prefixPath edge ih =>
    have lt := prefixPath.forward L.forward
    exact ih wx positive (L.ready_of_edge atEnd .before edge (by omega) positive wx
      (by intro no; cases no) (by intro no; cases no) (by intro no; cases no) (by intro no; cases no))

private theorem ready_back_middle {w m : Nat} {x : X}
    (path : I.graph.hb w m) (wx : I.writeOn x w) (mw : I.writeOn x m) (positive : 0 < w)
    (atEnd : L.Ready m w x .middle) : L.Ready w w x .beforeMiddle := by
  cases path with
  | edge edge =>
    exact L.ready_of_edge atEnd .enter edge (Nat.le_refl _) positive wx
      (by intro no; cases no) (fun _ ↦ mw) (by intro no; cases no) (by intro no; cases no)
  | tail prefixPath edge =>
    have lt := prefixPath.forward L.forward
    have previous := L.ready_of_edge atEnd .enter edge (by omega) positive wx
      (by intro no; cases no) (fun _ ↦ mw) (by intro no; cases no) (by intro no; cases no)
    exact L.ready_back_before prefixPath wx positive previous

private theorem ready_rejects {w : Nat} {x : X}
    (ready : L.Ready w w x .beforeMiddle) (wx : I.writeOn x w) : Unsafe M := by
  obtain ⟨t, dst, write⟩ := L.write wx
  obtain ⟨pre, path⟩ := L.reachable write
  obtain ⟨a, tag, scan⟩ := ready
  have equal := L.written_register (L.positive write) write tag
  subst a
  refine ⟨pre, _, _, t, x, dst, path, L.edge write, ?_⟩
  rcases scan with ⟨t', same, ops, finish, run⟩ | ⟨t', y, b, status, eq, mode, ops, f, run⟩
  · have eq := Option.some.inj (same.symm.trans (L.interprets write).1)
    subst t'
    exact Or.inl run.fact
  · rw [write] at eq
    cases eq
    rcases mode with ⟨different, _⟩ | ⟨_, rfl | ⟨rfl, _⟩⟩
    · exact False.elim (different rfl)
    · exact Or.inr (Or.inr run.fact)
    · exact Or.inr (Or.inl run.fact)

/-- Completeness of the revised rule system on every correctly indexed
concrete timeline. A canonical violating path compiles to an Unsafe derivation. -/
theorem complete (L : Timeline M I) (bad : ¬ I.graph.WRA I.writeOn) : Unsafe M := by
  obtain ⟨x, w, m, r, wx, mw, first, last, source⟩ :=
    Graph.wraWitness_lastWrite L.forward bad
  obtain ⟨_, _, write⟩ := L.write wx
  have positive := L.positive write
  have older := first.forward L.forward
  obtain ⟨p, tail, edge⟩ := unmarked_last_edge last
  have po : I.graph.po p r := by
    rcases edge with po | rf
    · exact po
    · have equal := L.uniqueRF rf source
      rcases tail with eq | ⟨path, _⟩
      · omega
      · have lt := path.reach.forward L.forward
        omega
  have readyMiddle : L.Ready m w x .middle := by
    rcases tail with rfl | ⟨path, _⟩
    · exact L.ready_seed rfl po source wx (by omega)
    · have order := path.reach.forward L.forward
      have ready : L.Ready p w x .afterMiddle :=
        L.ready_seed rfl po source wx (by omega)
      exact L.ready_back_tail path wx mw older positive ready
  exact L.ready_rejects (L.ready_back_middle first wx mw positive readyMiddle) wx

end Timeline
end RA.Algorithm2
