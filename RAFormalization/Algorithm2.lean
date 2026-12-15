import RAFormalization.WraSpec
import RAFormalization.RevisedWra
import RAFormalization.Figure11
import RAFormalization.AliasCompleteness
import RAFormalization.CopyAlias

/-! Algorithm 2 with the two-status repair of Figure 11. -/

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
  /-- Rule 6a. The read selects the target itself on an already hidden path. -/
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

/-- Rule 9 preserves status for both cursor kinds, including self-copies. -/
theorem Scan.copy_status {dst src : R} {x : X} {after before : Summary T R}
    (step : Scan (.copy dst src) x after before) : before.status = after.status := by
  cases step <;> rfl

/-- In the backward scan of a copy from a to b followed by a read of b, Rule 9 merges the
two register positions. The merged tuple is hidden exactly when the
incoming thread tuple was hidden. -/
theorem Scan.copy_read_iff {t : T} {x : X} {a b : R} {s s' : Status} (ne : a ≠ b) :
    (∃ mid, Scan (.read t x b) x ⟨s, a, .thread t⟩ mid ∧
      Scan (.copy b a) x mid ⟨s', a, .register a⟩) ↔ s' = s := by
  constructor
  · rintro ⟨mid, read, copy⟩
    have readStatus : mid.status = s := by cases read <;> rfl
    exact copy.copy_status.trans readStatus
  · intro eq
    subst s'
    refine ⟨⟨s, a, .register b⟩, .pending ne, ?_⟩
    simpa [RA.copyRegister, ne] using
      (Scan.copyRegister (T := T) (x := x) (status := s) (dst := b) (src := a)
        (a := a) (b := b))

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
    obtain ⟨pre, path⟩ := wf.2.2.2 _ _ _ edge
    exact ⟨pre, q, s, t, x, a, path, edge, facts⟩

/-- Any reported source write reaches a read of its own value on the same
variable. The happens-before constraints on the intermediate write are separate. -/
theorem unsafe_target_read {M : Machine Q T X R} (flag : Unsafe M) :
    ∃ (pre mid : List (Input T X R Unit)), ∃ q s u v t t' x dst src,
      Path M M.initial pre q ∧ M.edge q (.write t x dst) s ∧ Path M s mid u ∧
      M.edge u (.read t' x src) v ∧ origin mid src = some dst := by
  obtain ⟨pre, q, s, t, x, dst, prefixPath, write, facts⟩ := flag
  have live : Live M s dst x :=
    facts.elim Fact.targetLive Fact.targetLive
  obtain ⟨mid, u, v, t', src, suffixPath, read, originates⟩ := live_iff.mp live
  exact ⟨pre, mid, q, s, u, v, t, t', x, dst, src, prefixPath, write,
    suffixPath, read, originates⟩

/-- The tracked target read returns the source write's payload for every
assignment of write payloads to the intervening operations. -/
theorem reported_payload_at_target {A : Type} (mem : R → A) (value : A)
    {mid : List (Input T X R Unit)} {concrete : List (Input T X R A)} {dst src : R}
    (operations : concrete.map Prod.fst = mid.map Prod.fst)
    (h : origin mid src = some dst) :
    replay (update mem dst value) concrete src = value := by
  rw [replay_origin_some _ ((origin_eq_of_operations operations src).trans h)]
  simp [update]

/-- Section 3.2 requires that neither preprocessing pass flags Unsafe. -/
def Preprocessed (M : Machine Q T X R) : Prop :=
  ¬ GhostUnsafe M ∧ ¬ MismatchUnsafe M

/-- Proposition 3.9, with the machine and data domain fixed as in Section 3.3. -/
def Correct {A : Type} (M : Machine Q T X R) (zero : A) : Prop :=
  M.WellFormed → Preprocessed M → (M.ModelsWRA zero ↔ ¬ Unsafe M)

/-- Successful preprocessing gives a valid graph for every tagged initialized run. -/
def ValidGraphs (M : Machine Q T X R) : Prop :=
  ∀ (A : Type) (zero : A) {q xs}, Path M M.initial xs q →
    ∃ rf, ReadsFrom (taggedEvents zero xs) rf

/-- The target machine-level correctness statement for the revised Algorithm 2. -/
def CorrectAll (M : Machine Q T X R) : Prop :=
  ValidGraphs M → ((∀ (A : Type) (zero : A), M.ModelsWRA zero) ↔ ¬ Unsafe M)

/-- The concrete witness in Lemma 3.12, quantified over initialized tagged runs. -/
def HasWitness (M : Machine Q T X R) : Prop :=
  ∃ (A : Type) (zero : A) (q : Q) (xs : List (Input T X R A)), ∃ rf,
    Path M M.initial xs q ∧ ReadsFrom (taggedEvents zero xs) rf ∧
      BadWitness (taggedEvents zero xs) rf

/-- The reduction in Proposition 3.9 from machine consistency to the
soundness and completeness of the Unsafe derivations in Lemma 3.12. -/
theorem correct_iff_unsafe_iff_witness (M : Machine Q T X R) (valid : ValidGraphs M) :
    CorrectAll M ↔ (Unsafe M ↔ HasWitness M) := by
  classical
  have spec : (∀ (A : Type) (zero : A), M.ModelsWRA zero) ↔ ¬ HasWitness M := by
    rw [M.modelsAllWRA_iff_tagged]
    constructor
    · rintro all ⟨A, zero, q, xs, rf, path, wellFormed, bad⟩
      exact (M.noTaggedWitness_iff zero (valid A zero)).mp (all A zero)
        ⟨q, xs, rf, path, wellFormed, bad⟩
    · intro safe A zero
      apply (M.noTaggedWitness_iff zero (valid A zero)).mpr
      rintro ⟨q, xs, rf, path, wellFormed, bad⟩
      exact safe ⟨A, zero, q, xs, rf, path, wellFormed, bad⟩
  constructor
  · intro correct
    have neg : ¬ HasWitness M ↔ ¬ Unsafe M := spec.symm.trans (correct valid)
    constructor
    · intro flag
      by_cases existsWitness : HasWitness M
      · exact existsWitness
      · exact False.elim (neg.mp existsWitness flag)
    · intro witness
      by_cases flag : Unsafe M
      · exact flag
      · exact False.elim (neg.mpr flag witness)
  · intro equivalence _
    exact spec.trans (not_congr equivalence.symm)

/-- The intervening write may overwrite the copy destination b or use
another register. Only the final read's source a must survive it. -/
theorem unsafe_of_copy_read_write {M : Machine Q T X R} {q₀ q₁ q₂ q₃ q₄ q₅}
    {pre : List (Input T X R Unit)} {writer reader : T} {x : X} {a b c : R}
    (path : Path M M.initial pre q₀)
    (source : M.edge q₀ (.write writer x a) q₁)
    (copy : M.edge q₁ (.copy b a) q₂)
    (bridge : M.edge q₂ (.read reader x b) q₃)
    (middle : M.edge q₃ (.write reader x c) q₄)
    (finalRead : M.edge q₄ (.read reader x a) q₅)
    (distinct : a ≠ b) (survives : a ≠ c) : Unsafe M := by
  have hidden : Fact M q₃ .hidden a (.thread reader) x :=
    .step middle (.intermediate survives (.inl rfl)) (.seed finalRead)
  obtain ⟨⟨_, _, _⟩, readStep, copyStep⟩ :=
    (Scan.copy_read_iff (t := reader) (x := x) (s := .hidden) distinct).mpr rfl
  exact ⟨pre, q₀, q₁, writer, x, a, path, source,
    .inr (.step copy copyStep (.step bridge readStep hidden))⟩

/-- The original three-register regression is one instance of this pattern. -/
theorem detects_alias_witness : Unsafe AliasCompleteness.machine :=
  unsafe_of_copy_read_write (.nil _) AliasCompleteness.Edge.source
    AliasCompleteness.Edge.copy AliasCompleteness.Edge.bridge
    AliasCompleteness.Edge.intermediate AliasCompleteness.Edge.final (by decide) (by decide)

/-- Without an intervening write, Rule 5 and a merging copy stay visible. -/
theorem rejects_alias_false_positive : ¬ Unsafe CopyAlias.machine := by
  have invariant {q phase a cursor x} (fact : Fact CopyAlias.machine q phase a cursor x) :
      q ≠ 0 → phase = .visible := by
    induction fact with
    | seed _ => exact fun _ ↦ rfl
    | step edge scan _ ih =>
      intro nz
      cases edge <;> first | contradiction | specialize ih (by decide)
      all_goals cases scan <;> first | exact ih | contradiction
  rintro ⟨_, _, _, _, _, _, _, edge, fact⟩
  cases edge
  rcases fact with fact | fact <;> cases invariant fact (by decide)

theorem printed_not_sound :
    Figure11.Unsafe ∧ Figure11.machine.ModelsWRA (0 : Nat) :=
  ⟨Figure11.algorithm2_unsafe, fun path ↦ Figure11.machine_wra 0 path⟩

end RA.Algorithm2
