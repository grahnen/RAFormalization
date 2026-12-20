import RAFormalization.WraSpec
import RAFormalization.WraOrigins

/-! Algorithm 2 and the inference rules of Figure 11. -/

namespace RA.Algorithm2

inductive Status where
  | visible
  | hidden
  deriving DecidableEq

inductive Cursor (T R : Type) where
  | thread : T → Cursor T R
  | register : R → Cursor T R

variable {Q T X R : Type} [DecidableEq R]

structure Summary (T R : Type) where
  status : Status
  target : R
  cursor : Cursor T R

/-- Rule 4 alone enters hidden. Rule 5 preserves the status and Rule 6
requires the same register. Rules 8 and 8′ preserve all unaffected facts,
including equal registers. Rule 9 is typed substitution, also on self-copies. -/
inductive Scan : Op T X R → X → Summary T R → Summary T R → Prop
  | differentRead :
      x ≠ y → a ≠ b →
      Scan (.read t y b) x ⟨status, a, .thread t⟩ ⟨status, a, .register b⟩
  | differentWrite :
      x ≠ y → a ≠ b →
      Scan (.write t y b) x ⟨status, a, .register b⟩ ⟨status, a, .thread t⟩
  | intermediate :
      a ≠ b → (cursor = .thread t ∨ cursor = .register b) →
      Scan (.write t x b) x ⟨status, a, cursor⟩ ⟨.hidden, a, .thread t⟩
  /-- Rule 5. The read selects a different register and preserves status. -/
  | pending :
      a ≠ b →
      Scan (.read t x b) x ⟨status, a, .thread t⟩ ⟨status, a, .register b⟩
  /-- Rule 6. The read selects the target itself on an already hidden path. -/
  | sameSource :
      Scan (.read t x a) x ⟨.hidden, a, .thread t⟩ ⟨.hidden, a, .register a⟩
  | writeTransparent :
      a ≠ c → cursor ≠ .register c →
      Scan (.write t y c) x ⟨status, a, cursor⟩ ⟨status, a, cursor⟩
  | readTransparent :
      Scan (.read t y c) x ⟨status, a, cursor⟩ ⟨status, a, cursor⟩
  | copyThread :
      Scan (.copy dst src) x ⟨status, a, .thread t⟩
        ⟨status, copyRegister dst src a, .thread t⟩
  | copyRegister :
      Scan (.copy dst src) x ⟨status, a, .register b⟩
        ⟨status, copyRegister dst src a, .register (copyRegister dst src b)⟩

/-- Exact thread-to-register cases for a read on the target variable.
The selected register must be the one read, even on a hidden path. -/
theorem Scan.read_register_iff {t : T} {x : X} {a b c : R} {s s' : Status} :
    Scan (.read t x b) x ⟨s, a, .thread t⟩ ⟨s', a, .register c⟩ ↔
      s' = s ∧ c = b ∧ (a ≠ b ∨ s = .hidden) := by
  constructor
  · intro step
    cases step with
    | differentRead ne _ => exact False.elim (ne rfl)
    | pending ne => exact ⟨rfl, rfl, .inl ne⟩
    | sameSource => exact ⟨rfl, rfl, .inr rfl⟩
  · rintro ⟨rfl, rfl, allowed⟩
    by_cases same : a = c
    · subst c
      cases allowed.resolve_left (fun ne ↦ ne rfl)
      exact .sameSource
    · exact .pending same

/-- Rule 1 followed by the least closure under Figure 11. The path and
round presentations use this same single-step relation. -/
inductive Fact (M : Machine Q T X R) : Q → Status → R → Cursor T R → X → Prop
  | seed :
      M.edge q (.read t x a) s → Fact M q .visible a (.thread t) x
  | step :
      M.edge q op s → Scan op x ⟨status, a, cursor⟩ ⟨status', a', cursor'⟩ →
      Fact M s status a cursor x → Fact M q status' a' cursor' x

/-- Every propagation step rewinds the first register along its actual store
dependency. In particular a write to the tracked register cannot be skipped. -/
theorem Scan.target_predecessor {op : Op T X R} {x after before}
    (scan : Scan op x after before) : predecessor op after.target = some before.target := by
  cases scan with
  | differentRead => rfl
  | differentWrite _ ne => simp [predecessor, ne]
  | intermediate ne _ => simp [predecessor, ne]
  | pending => rfl
  | sameSource => rfl
  | readTransparent => rfl
  | writeTransparent ne _ => simp [predecessor, ne]
  | copyThread => rfl
  | copyRegister => rfl

/-- The target-register invariant from Appendix B.1. Every derived fact
has a suffix that reads the current contents of its first register on x. -/
theorem Fact.targetLive {M : Machine Q T X R} {q status a cursor x}
    (fact : Fact M q status a cursor x) : Live M q a x := by
  induction fact with
  | seed edge => exact .read edge
  | step edge scan _ ih => exact .back edge scan.target_predecessor ih

/-- Every possible target read can seed a visible thread fact, carried
backward through the operations that preserve the target's value. -/
theorem visible_of_targetLive {M : Machine Q T X R} {q a x} (live : Live M q a x) :
    ∃ thread, Fact M q .visible a (.thread thread) x := by
  induction live with
  | read edge => exact ⟨_, .seed edge⟩
  | @back q s op a b x edge pred _ ih =>
    obtain ⟨t, fact⟩ := ih
    cases op with
    | write thread var dst =>
      by_cases equal : a = dst
      · simp [predecessor, equal] at pred
      · have eq : a = b := by simpa [predecessor, equal] using pred
        subst b
        exact ⟨t, .step edge (.writeTransparent equal (by intro impossible; cases impossible)) fact⟩
    | read thread var src =>
      have eq : a = b := by simpa [predecessor] using pred
      subst b
      exact ⟨t, .step edge .readTransparent fact⟩
    | copy dst src =>
      have eq : copyRegister dst src a = b := by exact Option.some.inj pred
      exact ⟨t, eq ▸ Fact.step edge .copyThread fact⟩

/-- The target-origin component of the visible invariant, with the destination
thread existentially quantified. -/
theorem visible_iff_targetLive {M : Machine Q T X R} {q a x} :
    (∃ thread, Fact M q .visible a (.thread thread) x) ↔ Live M q a x :=
  ⟨fun ⟨_, fact⟩ ↦ fact.targetLive, visible_of_targetLive⟩

/-- The register-position invariant of Appendix B.7. A register cursor
always refers to a value that some continuation reads. -/
theorem Fact.cursorLive {M : Machine Q T X R} {q status a cursor x}
    (fact : Fact M q status a cursor x) :
    ∀ {b}, cursor = .register b → ∃ y, Live M q b y := by
  induction fact with
  | seed _ =>
    intro _ eq
    cases eq
  | step edge scan _ ih =>
    cases scan with
    | differentRead | pending | sameSource =>
      rintro _ ⟨⟩
      exact ⟨_, .read edge⟩
    | differentWrite | intermediate | copyThread => intro _ eq; cases eq
    | readTransparent =>
      intro b eq
      obtain ⟨y, live⟩ := ih eq
      exact ⟨y, .back edge rfl live⟩
    | writeTransparent _ ne =>
      rintro b rfl
      obtain ⟨y, live⟩ := ih rfl
      have registerNe : b ≠ _ := fun equal ↦ ne (congrArg Cursor.register equal)
      exact ⟨y, .back edge (by simp [predecessor, registerNe]) live⟩
    | copyRegister =>
      rintro _ ⟨⟩
      obtain ⟨y, live⟩ := ih rfl
      exact ⟨y, .back edge rfl live⟩

/-- Rule 7 reports the state immediately before the write. -/
def FailureAt (M : Machine Q T X R) (q : Q) : Prop :=
  ∃ s t x a, M.edge q (.write t x a) s ∧
    (Fact M s .hidden a (.thread t) x ∨ Fact M s .hidden a (.register a) x)

/-- Rule 7 identifies a write and a suffix whose final read uses its payload. -/
theorem FailureAt.target_read {M : Machine Q T X R} {q : Q} (flag : FailureAt M q) :
    ∃ (mid : List (Input T X R Unit)), ∃ s u v t t' x dst src,
      M.edge q (.write t x dst) s ∧ Path M s mid u ∧
      M.edge u (.read t' x src) v ∧ origin mid src = some dst := by
  obtain ⟨s, t, x, dst, write, facts⟩ := flag
  have live : Live M s dst x := facts.elim Fact.targetLive Fact.targetLive
  obtain ⟨mid, u, v, t', src, suffixPath, read, originates⟩ := live_iff.mp live
  exact ⟨mid, s, u, v, t, t', x, dst, src, write, suffixPath, read, originates⟩

/-- Figure 11, rule 7. Only hidden tuples can flag a write. -/
def Unsafe (M : Machine Q T X R) : Prop :=
  ∃ (pre : List (Input T X R Unit)), ∃ q s t x a,
    Path M M.initial pre q ∧ M.edge q (.write t x a) s ∧
    (Fact M s .hidden a (.thread t) x ∨ Fact M s .hidden a (.register a) x)

/-- With Section 2.1 reachability the prefix in Unsafe adds no restriction. -/
theorem unsafe_iff_rule7 {M : Machine Q T X R} (wf : M.WellFormed) :
    Unsafe M ↔ ∃ q s t x a, M.edge q (.write t x a) s ∧
      (Fact M s .hidden a (.thread t) x ∨ Fact M s .hidden a (.register a) x) := by
  constructor
  · rintro ⟨_, q, s, t, x, a, _, edge, facts⟩
    exact ⟨q, s, t, x, a, edge, facts⟩
  · rintro ⟨q, s, t, x, a, edge, facts⟩
    obtain ⟨pre, path⟩ := wf.2.2 _ _ _ edge
    exact ⟨pre, q, s, t, x, a, path, edge, facts⟩

end RA.Algorithm2
