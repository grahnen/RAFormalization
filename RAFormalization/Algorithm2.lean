import RAFormalization.WraSpec
import RAFormalization.Figure11
import RAFormalization.AliasCompleteness
import RAFormalization.CopyAlias

/-! A relational specification of the revised WRA pass of Algorithm 2. -/

namespace RA.Algorithm2

inductive Status where
  | visible
  | hidden
  | link
  deriving DecidableEq

inductive Cursor (T R : Type) where
  | thread : T → Cursor T R
  | register : R → Cursor T R

variable {Q T X R : Type} [DecidableEq R]

/-- The link state remembers a same-variable read that leads to an already
established intermediate write. -/
inductive Fact (M : Machine Q T X R) : Q → Status → R → Cursor T R → X → Prop
  | seed :
      M.edge q (.read t x a) s → Fact M q .visible a (.thread t) x
  | differentRead :
      M.edge q (.read t y b) s → x ≠ y → a ≠ b → status ≠ .link →
      Fact M s status a (.thread t) x → Fact M q status a (.register b) x
  | differentWrite :
      M.edge q (.write t y b) s → x ≠ y → a ≠ b → status ≠ .link →
      Fact M s status a (.register b) x → Fact M q status a (.thread t) x
  | intermediate :
      M.edge q (.write t x b) s → a ≠ b →
      (cursor = .thread t ∨ cursor = .register b) →
      Fact M s status a cursor x → Fact M q .hidden a (.thread t) x
  | pending :
      M.edge q (.read t x b) s → a ≠ b → status ≠ .link →
      Fact M s status a (.thread t) x → Fact M q .hidden a (.register b) x
  | sameSource :
      M.edge q (.read t x a) s → Fact M s .hidden a (.thread t) x →
      Fact M q .hidden a (.register a) x
  | followLink :
      M.edge q (.read t x b) s → a ≠ b → Fact M s .hidden a (.thread t) x →
      Fact M q .link a (.register b) x
  | readTransparent :
      M.edge q (.read t y b) s → Fact M s status a cursor x → Fact M q status a cursor x
  | writeTransparent :
      M.edge q (.write t y b) s → a ≠ b → cursor ≠ .register b →
      Fact M s status a cursor x → Fact M q status a cursor x
  | copyThread :
      M.edge q (.copy dst src) s → Fact M s status a (.thread t) x →
      Fact M q status (if a = dst then src else a) (.thread t) x
  | copyRegister :
      M.edge q (.copy dst src) s →
      (status = .link ∨ a = b ∨ (if a = dst then src else a) ≠ (if b = dst then src else b)) →
      Fact M s status a (.register b) x →
      Fact M q status (if a = dst then src else a) (.register (if b = dst then src else b)) x

/-- The target-register invariant from Appendix B.1. Every derived fact
has a suffix that reads the current contents of its first register on x. -/
theorem Fact.targetLive {M : Machine Q T X R} {q status a cursor x}
    (fact : Fact M q status a cursor x) : Live M q a x := by
  induction fact with
  | seed edge => exact .read edge
  | differentRead edge _ _ _ _ ih => exact .back edge rfl ih
  | differentWrite edge _ ne _ _ ih =>
    exact .back edge (by simp [predecessor, ne]) ih
  | intermediate edge ne _ _ ih =>
    exact .back edge (by simp [predecessor, ne]) ih
  | pending edge _ _ _ ih => exact .back edge rfl ih
  | sameSource edge _ ih => exact .back edge rfl ih
  | followLink edge _ _ ih => exact .back edge rfl ih
  | readTransparent edge _ ih => exact .back edge rfl ih
  | writeTransparent edge ne _ _ ih =>
    exact .back edge (by simp [predecessor, ne]) ih
  | copyThread edge _ ih => exact .back edge rfl ih
  | copyRegister edge _ _ ih => exact .back edge rfl ih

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
        exact ⟨t, .writeTransparent edge equal (by intro impossible; cases impossible) fact⟩
    | read thread var src =>
      have eq : a = b := by simpa [predecessor] using pred
      subst b
      exact ⟨t, .readTransparent edge fact⟩
    | copy dst src =>
      have eq : (if a = dst then src else a) = b := by simpa [predecessor] using pred
      exact ⟨t, eq ▸ Fact.copyThread edge fact⟩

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
  | differentRead edge _ _ _ _ _ =>
    rintro _ ⟨⟩
    exact ⟨_, .read edge⟩
  | differentWrite _ _ _ _ _ _ =>
    intro _ eq
    cases eq
  | intermediate _ _ _ _ _ =>
    intro _ eq
    cases eq
  | pending edge _ _ _ _ =>
    rintro _ ⟨⟩
    exact ⟨_, .read edge⟩
  | sameSource edge _ _ =>
    rintro _ ⟨⟩
    exact ⟨_, .read edge⟩
  | followLink edge _ _ _ =>
    rintro _ ⟨⟩
    exact ⟨_, .read edge⟩
  | readTransparent edge _ ih =>
    intro b eq
    obtain ⟨y, live⟩ := ih eq
    exact ⟨y, .back edge rfl live⟩
  | writeTransparent edge _ ne _ ih =>
    rintro b rfl
    obtain ⟨y, live⟩ := ih rfl
    have registerNe : b ≠ _ := fun equal ↦ ne (congrArg Cursor.register equal)
    exact ⟨y, .back edge (by simp [predecessor, registerNe]) live⟩
  | copyThread _ _ _ =>
    intro _ eq
    cases eq
  | copyRegister edge _ _ ih =>
    rintro _ ⟨⟩
    obtain ⟨y, live⟩ := ih rfl
    exact ⟨y, .back edge rfl live⟩

/-- A link follows an earlier read's register until it either reaches its
source write or closes the violation at the final read's source. -/
theorem Fact.link_register {M : Machine Q T X R} {q status a cursor x}
    (fact : Fact M q status a cursor x) (isLink : status = .link) :
    ∃ b, cursor = .register b := by
  induction fact with
  | seed _ => cases isLink
  | differentRead _ _ _ ne _ _ => exact False.elim (ne isLink)
  | differentWrite _ _ _ ne _ _ => exact False.elim (ne isLink)
  | intermediate _ _ _ _ _ => cases isLink
  | pending _ _ _ _ _ => cases isLink
  | sameSource _ _ _ => cases isLink
  | followLink _ _ _ _ => exact ⟨_, rfl⟩
  | readTransparent _ _ ih => exact ih isLink
  | writeTransparent _ _ _ _ ih => exact ih isLink
  | copyThread _ _ ih =>
    obtain ⟨_, impossible⟩ := ih isLink
    cases impossible
  | copyRegister _ _ _ _ => exact ⟨_, rfl⟩

/-- Failure at a reachable write transition, as in the tool's reachability pruning. -/
def Unsafe (M : Machine Q T X R) : Prop :=
  ∃ (pre : List (Input T X R Unit)), ∃ q s t x a,
    Path M M.initial pre q ∧ M.edge q (.write t x a) s ∧
      (Fact M s .hidden a (.thread t) x ∨ Fact M s .hidden a (.register a) x ∨
        Fact M s .link a (.register a) x)

/-- Any reported source write reaches a read of its own value on the same
variable. The happens-before constraints on the intermediate write are separate. -/
theorem unsafe_target_read {M : Machine Q T X R} (flag : Unsafe M) :
    ∃ (pre mid : List (Input T X R Unit)), ∃ q s u v t t' x dst src,
      Path M M.initial pre q ∧ M.edge q (.write t x dst) s ∧ Path M s mid u ∧
      M.edge u (.read t' x src) v ∧ origin mid src = some dst := by
  obtain ⟨pre, q, s, t, x, dst, prefixPath, write, facts⟩ := flag
  have live : Live M s dst x :=
    facts.elim Fact.targetLive (fun h ↦ h.elim Fact.targetLive Fact.targetLive)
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

/-- Successful preprocessing gives a valid graph for every tagged initialized run. -/
def Preprocessed (M : Machine Q T X R) : Prop :=
  ∀ (A : Type) (zero : A) {q xs}, Path M M.initial xs q →
    ∃ rf, ReadsFrom (taggedEvents zero xs) rf

/-- The target machine-level correctness statement for the revised Algorithm 2. -/
def Correct (M : Machine Q T X R) : Prop :=
  Preprocessed M → ((∀ (A : Type) (zero : A), M.ModelsWRA zero) ↔ ¬ Unsafe M)

/-- The concrete witness in Lemma 3.12, quantified over initialized tagged runs. -/
def HasWitness (M : Machine Q T X R) : Prop :=
  ∃ (A : Type) (zero : A) (q : Q) (xs : List (Input T X R A)), ∃ rf,
    Path M M.initial xs q ∧ ReadsFrom (taggedEvents zero xs) rf ∧
      BadWitness (taggedEvents zero xs) rf

/-- The reduction in Proposition 3.9 from machine consistency to the
soundness and completeness of the Unsafe derivations in Lemma 3.12. -/
theorem correct_iff_unsafe_iff_witness (M : Machine Q T X R) (valid : Preprocessed M) :
    Correct M ↔ (Unsafe M ↔ HasWitness M) := by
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

/-- The revised rules recover the reads-from edge through the alias in the
completeness regression. -/
theorem detects_alias_witness : Unsafe AliasCompleteness.machine := by
  let m := AliasCompleteness.machine
  have tail : Fact m 4 .visible 0 (.thread true) () :=
    .seed AliasCompleteness.Edge.final
  have viaMiddle : Fact m 3 .hidden 0 (.thread true) () :=
    .intermediate AliasCompleteness.Edge.intermediate (by decide) (Or.inl rfl) tail
  have throughRead : Fact m 2 .link 0 (.register 1) () :=
    .followLink AliasCompleteness.Edge.bridge (by decide) viaMiddle
  have throughCopy : Fact m 1 .link 0 (.register 0) () :=
    .copyRegister AliasCompleteness.Edge.copy (Or.inl rfl) throughRead
  exact ⟨[], 0, 1, false, (), 0, .nil _, AliasCompleteness.Edge.source,
    Or.inr (Or.inr throughCopy)⟩

/-- The alias false positive stays excluded after the link rule is added. -/
theorem rejects_alias_false_positive : ¬ Unsafe CopyAlias.machine := by
  have invariant {q phase a cursor x} (fact : Fact CopyAlias.machine q phase a cursor x) :
      q ≠ 0 → phase = .visible ∨
        (phase = .hidden ∧ ∃ b, cursor = .register b ∧ a ≠ b) := by
    induction fact with
    | seed _ => exact fun _ ↦ Or.inl rfl
    | differentRead edge different _ _ _ _ =>
      cases different (Subsingleton.elim _ _)
    | differentWrite edge different _ _ _ _ =>
      cases different (Subsingleton.elim _ _)
    | intermediate edge _ _ _ _ =>
      cases edge
      simp
    | pending edge different _ _ _ =>
      exact fun _ ↦ Or.inr ⟨rfl, _, rfl, different⟩
    | sameSource edge _ ih =>
      cases edge <;> simp at *
      all_goals
        intro _
        obtain impossible | ⟨_, _, impossible, _⟩ := ih (by decide)
        · cases impossible
        · cases impossible
    | followLink edge _ _ ih =>
      cases edge <;> simp at *
      all_goals
        intro _
        obtain impossible | ⟨_, _, impossible, _⟩ := ih (by decide)
        · cases impossible
        · cases impossible
    | readTransparent edge _ ih =>
      cases edge <;> exact fun _ ↦ ih (by decide)
    | writeTransparent edge _ _ _ _ =>
      cases edge
      simp
    | copyThread edge _ ih =>
      cases edge
      intro _
      obtain phase | ⟨_, _, impossible, _⟩ := ih (by decide)
      · exact Or.inl phase
      · cases impossible
    | copyRegister edge allowed _ ih =>
      cases edge
      intro _
      obtain phase | ⟨phase, _, equal, distinct⟩ := ih (by decide)
      · exact Or.inl phase
      · cases equal
        rcases allowed with impossible | impossible | distinct'
        · cases phase.symm.trans impossible
        · exact False.elim (distinct impossible)
        · exact Or.inr ⟨phase, _, rfl, distinct'⟩
  rintro ⟨_, _, _, _, _, _, _, edge, fact⟩
  cases edge
  rcases fact with fact | fact | fact
  · obtain impossible | ⟨_, _, impossible, _⟩ := invariant fact (by decide)
    · cases impossible
    · cases impossible
  · obtain impossible | ⟨_, _, eq, distinct⟩ := invariant fact (by decide)
    · cases impossible
    · cases eq
      exact distinct rfl
  · obtain impossible | ⟨impossible, _⟩ := invariant fact (by decide) <;> cases impossible

theorem printed_not_sound :
    Figure11.Unsafe ∧ Figure11.machine.ModelsWRA (0 : Nat) :=
  ⟨Figure11.algorithm2_unsafe, fun path ↦ Figure11.machine_wra 0 path⟩

end RA.Algorithm2
