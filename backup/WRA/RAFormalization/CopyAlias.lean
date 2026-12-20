import RAFormalization.Trace

/-! Copying the target value can cause a false positive after removing rule 6's b branch. -/

namespace RA.CopyAlias

inductive Edge : Nat → Op Bool Unit Bool → Nat → Prop
  | write : Edge 0 (.write false () false) 1
  | copy : Edge 1 (.copy true false) 2
  | readCopy : Edge 2 (.read true () true) 3
  | readOriginal : Edge 3 (.read true () false) 4

def machine : Machine Nat Bool Unit Bool := ⟨0, Edge⟩

/-- The fragment of the remaining rules used by the counterexample. -/
inductive Tuple : Bool → Nat → Bool → (Bool ⊕ Bool) → Prop
  | rule1 : Edge q (.read t () a) s → Tuple false q a (.inl t)
  | rule5 : Edge q (.read t () b) s → a ≠ b →
      Tuple false s a (.inl t) → Tuple true q a (.inr b)
  | rule9 : Edge q (.copy dst src) s → dst ≠ src →
      Tuple true s a (.inr b) →
      Tuple true q (if a = dst then src else a) (.inr (if b = dst then src else b))

def Unsafe : Prop :=
  ∃ q s t a, Edge q (.write t () a) s ∧ Tuple true s a (.inr a)

theorem flags_unsafe : Unsafe := by
  refine ⟨0, 1, false, false, .write, ?_⟩
  exact Tuple.rule9 Edge.copy (by decide)
    (Tuple.rule5 Edge.readCopy (by decide) (Tuple.rule1 Edge.readOriginal))

private def full (v : A) : List (Event Bool Unit A) :=
  [⟨.write, false, (), v⟩, ⟨.read, true, (), v⟩, ⟨.read, true, (), v⟩]

private theorem events_prefix {q : Nat} {xs : List (Input Bool Unit Bool A)}
    (zero : A) (path : Path machine 0 xs q) :
    ∃ v n, events (fun _ ↦ zero) xs = (full v).take n := by
  cases path with
  | nil => exact ⟨zero, 0, rfl⟩
  | @cons _ _ _ _ v _ e path =>
    cases e
    cases path with
    | nil => exact ⟨v, 1, rfl⟩
    | cons e path =>
      cases e
      cases path with
      | nil => exact ⟨v, 1, rfl⟩
      | cons e path =>
        cases e
        cases path with
        | nil => exact ⟨v, 2, rfl⟩
        | cons e path =>
          cases e
          cases path with
          | nil => exact ⟨v, 3, rfl⟩
          | cons e _ => cases e

private theorem classify {v : A} {i : Nat} {e : Event Bool Unit A}
    (h : (full v)[i]? = some e) :
    (i = 0 ∧ e = ⟨.write, false, (), v⟩) ∨
    ((i = 1 ∨ i = 2) ∧ e = ⟨.read, true, (), v⟩) := by
  rcases i with _ | (_ | (_ | i)) <;> simp_all [full]

private theorem lookup {es : List A} {n i : Nat} {e : A}
    (h : (es.take n)[i]? = some e) : es[i]? = some e ∧ i < n := by
  rw [List.getElem?_take] at h
  split at h <;> simp_all

private def source (n : Nat) : Rel := fun i j ↦ i = 0 ∧ (j = 1 ∨ j = 2) ∧ j < n

private theorem prefix_rf (v : A) (n : Nat) :
    ReadsFrom ((full v).take n) (source n) := by
  constructor
  · rintro i j ⟨rfl, hj, h⟩
    have h0 : 0 < n := by omega
    rcases hj with rfl | rfl <;>
      exact ⟨by decide, ⟨.write, false, (), v⟩, by simp [full, h0],
        ⟨.read, true, (), v⟩, by simp [full, h], rfl, rfl, rfl, rfl⟩
  · intro j r hr kind
    obtain ⟨hr, jn⟩ := lookup hr
    rcases classify hr with ⟨rfl, rfl⟩ | ⟨hj, rfl⟩
    · cases kind
    · exact ⟨0, ⟨rfl, hj, jn⟩, fun _ h ↦ h.1⟩

private theorem one_write (v : A) (n i : Nat)
    (h : writeOn ((full v).take n) () i) : i = 0 := by
  obtain ⟨e, he, kind, _⟩ := h
  rcases classify (lookup (Option.mem_def.mp he)).1 with ⟨eq, _⟩ | ⟨_, rfl⟩
  · exact eq
  · cases kind

/-- Every run has a valid reads-from graph and at most one write. -/
theorem machine_wra (zero : A) {q : Nat} {xs : List (Input Bool Unit Bool A)}
    (path : Path machine machine.initial xs q) :
    ∃ rf, ReadsFrom (events (fun _ ↦ zero) xs) rf ∧
      (traceGraph (events (fun _ ↦ zero) xs) rf).WRA (writeOn (events (fun _ ↦ zero) xs)) := by
  obtain ⟨v, n, eq⟩ := events_prefix zero path
  rw [eq]
  have rf := prefix_rf v n
  have fwd := traceGraph_forward rf
  refine ⟨source n, rf, fwd.acyclic, ?_⟩
  rintro ⟨⟨⟩, i, j, _, wi, wj, ij, _, _⟩
  have lt := ij.forward fwd
  have hi := one_write v n i wi
  have hj := one_write v n j wj
  omega

private theorem no_initial_live {a : Bool} : ¬ Live machine machine.initial a () := by
  change ¬ Live machine 0 a ()
  intro h
  cases h with
  | read e => cases e
  | back e hwrite h =>
    cases e
    cases h with
    | read e => cases e
    | back e hcopy _ =>
      cases e
      simp [predecessor] at hcopy hwrite
      simp [hcopy] at hwrite

theorem preprocessing_passes :
    (¬ ∃ a x, Live machine machine.initial a x) ∧ ¬ MismatchUnsafe machine := by
  constructor
  · rintro ⟨a, ⟨⟩, h⟩
    exact no_initial_live h
  · rintro ⟨_, _, _, _, ⟨⟩, _, ⟨⟩, _, _, ne, _⟩
    exact ne rfl

/-- Soundness still fails for the rule set without rule 6's b branch. -/
theorem patched_counterexample :
    Unsafe ∧ (¬ ∃ a x, Live machine machine.initial a x) ∧ ¬ MismatchUnsafe machine ∧
      ∀ {q : Nat} {xs : List (Input Bool Unit Bool Nat)},
        Path machine machine.initial xs q →
        ∃ rf, ReadsFrom (events (fun _ ↦ 0) xs) rf ∧
          (traceGraph (events (fun _ ↦ 0) xs) rf).WRA (writeOn (events (fun _ ↦ 0) xs)) :=
  ⟨flags_unsafe, preprocessing_passes.1, preprocessing_passes.2, machine_wra 0⟩

end RA.CopyAlias
