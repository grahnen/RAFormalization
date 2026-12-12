import RAFormalization.WraReplayGraph

/-! Backward replay through the gaps between the selected graph edges. -/

namespace RA.Algorithm2

variable {Q T X R : Type} [DecidableEq R]

private theorem origin_cons_some {op : Op T X R} {ops : List (Input T X R Unit)} {a b : R}
    (h : origin ((op, ()) :: ops) a = some b) :
    ∃ c, origin ops a = some c ∧ predecessor op c = some b := by
  cases eq : origin ops a with
  | none => simp [origin, eq] at h
  | some c => exact ⟨c, rfl, by simpa [origin, eq] using h⟩

/-- Between two selected events on one thread, ordinary transparency and copy
rules can rewind any target value that survives the gap. -/
theorem ScanRun.prepend_thread {M : Machine Q T X R} {q s f x status a b t}
    {prefixOps suffixOps : List (Input T X R Unit)}
    (path : Path M q prefixOps s)
    (suffixRun : ScanRun M s suffixOps f x ⟨status, a, .thread t⟩)
    (originTarget : origin prefixOps a = some b) :
    ScanRun M q (prefixOps ++ suffixOps) f x ⟨status, b, .thread t⟩ := by
  induction path generalizing b with
  | nil =>
    simp [origin] at originTarget
    subst b
    exact suffixRun
  | @cons q s u op value tail edge _ ih =>
    cases value
    obtain ⟨c, tailOrigin, pred⟩ := origin_cons_some originTarget
    have next := ih suffixRun tailOrigin
    cases op with
    | read thread var src =>
      have eq : c = b := Option.some.inj pred
      subst b
      exact .step edge .readTransparent next
    | write thread var dst =>
      by_cases equal : c = dst
      · simp [predecessor, equal] at pred
      · have eq : c = b := by simpa [predecessor, equal] using pred
        subst b
        exact .step edge (.writeTransparent equal (by intro no; cases no)) next
    | copy dst src =>
      have eq : copyRegister dst src c = b := Option.some.inj pred
      exact eq ▸ ScanRun.step edge Scan.copyThread next

/-- A gap can also be crossed while tracking two source values. A speculative
obligation requires distinct origins, whereas an established link may alias. -/
theorem ScanRun.prepend_register {M : Machine Q T X R} {q s f x status a b a' b'}
    {prefixOps suffixOps : List (Input T X R Unit)}
    (path : Path M q prefixOps s)
    (suffixRun : ScanRun M s suffixOps f x ⟨status, a, .register b⟩)
    (target : origin prefixOps a = some a') (cursor : origin prefixOps b = some b')
    (guard : status = .link ∨ a = b ∨ a' ≠ b') :
    ScanRun M q (prefixOps ++ suffixOps) f x ⟨status, a', .register b'⟩ := by
  induction path generalizing a' b' with
  | nil =>
    simp [origin] at target cursor
    subst a'
    subst b'
    exact suffixRun
  | @cons q s u op value tail edge _ ih =>
    cases value
    obtain ⟨c, tc, pc⟩ := origin_cons_some target
    obtain ⟨d, td, pd⟩ := origin_cons_some cursor
    have guardTail : status = .link ∨ a = b ∨ c ≠ d := by
      rcases guard with link | equal | origins
      · exact .inl link
      · exact .inr (.inl equal)
      · right
        right
        intro eq
        subst d
        exact origins (Option.some.inj (pc.symm.trans pd))
    have next := ih suffixRun tc td guardTail
    cases op with
    | read thread var src =>
      have ec : c = a' := Option.some.inj pc
      have ed : d = b' := Option.some.inj pd
      subst a'
      subst b'
      exact .step edge .readTransparent next
    | write thread var dst =>
      have nc : c ≠ dst := by
        intro eq
        simp [predecessor, eq] at pc
      have nd : d ≠ dst := by
        intro eq
        simp [predecessor, eq] at pd
      have ec : c = a' := by simpa [predecessor, nc] using pc
      have ed : d = b' := by simpa [predecessor, nd] using pd
      subst a'
      subst b'
      exact .step edge (.writeTransparent nc (fun eq ↦ nd (Cursor.register.inj eq))) next
    | copy dst src =>
      have ec : copyRegister dst src c = a' := Option.some.inj pc
      have ed : copyRegister dst src d = b' := Option.some.inj pd
      have allowed : status = .link ∨ c = d ∨
          copyRegister dst src c ≠ copyRegister dst src d := by
        rcases guard with link | equal | distinct
        · exact .inl link
        · subst b
          exact .inr (.inl (Option.some.inj (tc.symm.trans td)))
        · exact .inr (.inr (fun eq ↦ distinct (ec.symm.trans (eq.trans ed))))
      exact ec ▸ ed ▸ ScanRun.step edge (.copyRegister allowed) next

private theorem tagged_origin (n : Nat) (ops : List (Input T X R A)) (reg : R) :
    origin (tag n ops) reg = origin ops reg := by
  apply origin_eq_of_operations
  have erased := congrArg (List.map Prod.fst) (tag_forget n ops)
  simpa [List.map_map, Function.comp_def] using erased

/-- If no initial register supplies a replayed value, one of the writes
in the replay supplied it. Its tag is at least the first replay position. -/
theorem tag_lower_of_origin_none {A : Type} (n : Nat) (mem : R → Nat × A)
    (ops : List (Input T X R A)) (reg : R) (fresh : origin ops reg = none) :
    n ≤ (replay mem (tag n ops) reg).1 := by
  induction ops generalizing n mem with
  | nil => simp [origin] at fresh
  | cons step tail ih =>
    rcases step with ⟨op, payload⟩
    change n ≤ (replay (execute mem (op, n, payload)) (tag (n + 1) tail) reg).1
    cases found : origin tail reg with
    | none => exact Nat.le_trans (Nat.le_succ _) (ih _ _ found)
    | some prior =>
      have pred : predecessor op prior = none := by simpa [origin, found] using fresh
      have back : origin (tag (n + 1) tail) reg = some prior :=
        (tagged_origin _ _ _).trans found
      rw [replay_origin_some _ back, predecessor_correct mem (op, n, payload) prior]
      simp [pred]

/-- A tag older than the gap identifies a surviving register at its start,
so the corresponding cursor can be taken through the gap. -/
theorem older_tag_rewinds {A : Type} (n : Nat) (mem : R → Nat × A)
    (ops : List (Input T X R A)) (reg : R)
    (older : (replay mem (tag n ops) reg).1 < n) :
    ∃ prior, origin ops reg = some prior ∧
      mem prior = replay mem (tag n ops) reg := by
  cases h : origin ops reg with
  | none => exact False.elim (Nat.not_lt_of_ge (tag_lower_of_origin_none n mem ops reg h) older)
  | some prior =>
    have base := replay_origin_some mem ((tagged_origin n ops reg).trans h)
    exact ⟨prior, rfl, base.symm⟩

/-- A same-variable reads-from hop can be taken after an intermediate write
has been identified. The register may differ from the final target until
the intervening copies have been traced back. -/
theorem ScanRun.prepend_link_read {M : Machine Q T X R} {q s f t x target src}
    {suffixOps : List (Input T X R Unit)}
    (read : M.edge q (.read t x src) s)
    (run : ScanRun M s suffixOps f x ⟨.hidden, target, .thread t⟩) :
    ∃ status, (status = .link ∨ status = .hidden ∧ target = src) ∧
      ScanRun M q ((.read t x src, ()) :: suffixOps) f x ⟨status, target, .register src⟩ := by
  by_cases same : target = src
  · subst src
    exact ⟨.hidden, Or.inr ⟨rfl, rfl⟩, .step read .sameSource run⟩
  · exact ⟨.link, Or.inl rfl, .step read (.followLink same) run⟩

/-- If the first happens-before hop is an earlier read of the source value,
the revised rules follow that hop through any intervening copies. This is
the general case behind the alias-completeness example. -/
theorem unsafe_of_alias_link {M : Machine Q T X R} {q s p u f}
    {sourceThread readThread : T} {x : X} {a target src : R}
    {pre gap suffixOps : List (Input T X R Unit)}
    (prefixPath : Path M M.initial pre q)
    (sourceWrite : M.edge q (.write sourceThread x a) s)
    (gapPath : Path M s gap p)
    (read : M.edge p (.read readThread x src) u)
    (committed : ScanRun M u suffixOps f x ⟨.hidden, target, .thread readThread⟩)
    (targetOrigin : origin gap target = some a) (earlyOrigin : origin gap src = some a) :
    Unsafe M := by
  obtain ⟨status, phase, afterRead⟩ := ScanRun.prepend_link_read read committed
  have allowed : status = .link ∨ target = src ∨ a ≠ a :=
    phase.elim Or.inl (fun hidden ↦ Or.inr (Or.inl hidden.2))
  have scan := ScanRun.prepend_register gapPath afterRead targetOrigin earlyOrigin allowed
  refine ⟨pre, q, s, sourceThread, x, a, prefixPath, sourceWrite, Or.inr ?_⟩
  rcases phase with rfl | ⟨rfl, _⟩
  · exact Or.inr scan.fact
  · exact Or.inl scan.fact

end RA.Algorithm2
