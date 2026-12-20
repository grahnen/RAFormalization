import RAFormalization.Trace

/-! A false positive of Figure 11, using the second branch of rule 6. -/

namespace RA.Figure11

/-- Thread true writes b, thread false writes a, then thread true reads b, overwrites b, and reads a. -/
inductive Edge : Nat → Op Bool Unit Bool → Nat → Prop
  | wB : Edge 0 (.write true () true) 1
  | wA : Edge 1 (.write false () false) 2
  | rB : Edge 2 (.read true () true) 3
  | wB' : Edge 3 (.write true () true) 4
  | rA : Edge 4 (.read true () false) 5

def machine : Machine Nat Bool Unit Bool := ⟨0, Edge⟩

/-- The fragment of Figure 11 needed for the derivation. -/
inductive Tuple : Bool → Nat → Bool → (Bool ⊕ Bool) → Prop
  | rule1 : Edge q (.read t () a) s → Tuple false q a (.inl t)
  | rule4 : Edge q (.write t () b) s → a ≠ b →
      Tuple false s a (.inl t) → Tuple true q a (.inl t)
  | rule6b : Edge q (.read t () b) s → a ≠ b →
      Tuple true s a (.inl t) → Tuple true q a (.inr a)

def Unsafe : Prop :=
  ∃ q s t a, Edge q (.write t () a) s ∧ Tuple true s a (.inr a)

theorem algorithm2_unsafe : Unsafe := by
  refine ⟨1, 2, false, false, .wA, ?_⟩
  exact .rule6b .rB (by decide) (.rule4 .wB' (by decide) (.rule1 .rA))

def full (a b c : A) : List (Event Bool Unit A) :=
  [⟨.write, true, (), b⟩, ⟨.write, false, (), a⟩, ⟨.read, true, (), b⟩,
    ⟨.write, true, (), c⟩, ⟨.read, true, (), a⟩]

def source : Rel := fun i j ↦ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 4)

private theorem eligible {a b c : A} {i : Nat} {e : Event Bool Unit A}
    (h : (full a b c)[i]? = some e) :
    (i = 0 ∧ e = ⟨.write, true, (), b⟩) ∨
    (i = 1 ∧ e = ⟨.write, false, (), a⟩) ∨
    (i = 2 ∧ e = ⟨.read, true, (), b⟩) ∨
    (i = 3 ∧ e = ⟨.write, true, (), c⟩) ∨
    (i = 4 ∧ e = ⟨.read, true, (), a⟩) := by
  rcases i with _ | (_ | (_ | (_ | (_ | i)))) <;> simp_all [full]

private theorem events_prefix {q : Nat} {xs : List (Input Bool Unit Bool A)}
    (zero : A) (h : Path machine 0 xs q) :
    ∃ a b c, events (fun _ ↦ zero) xs = (full a b c).take q := by
  cases h with
  | nil => exact ⟨zero, zero, zero, rfl⟩
  | @cons _ _ _ _ b _ e h =>
    cases e
    cases h with
    | nil => exact ⟨zero, b, zero, rfl⟩
    | @cons _ _ _ _ a _ e h =>
      cases e
      cases h with
      | nil => exact ⟨a, b, zero, rfl⟩
      | cons e h =>
        cases e
        cases h with
        | nil => exact ⟨a, b, zero, rfl⟩
        | @cons _ _ _ _ c _ e h =>
          cases e
          cases h with
          | nil => exact ⟨a, b, c, rfl⟩
          | cons e h =>
            cases e
            cases h with
            | nil => exact ⟨a, b, c, rfl⟩
            | cons e _ => cases e

private theorem prefix_lookup {es : List A} {n i : Nat} {e : A}
    (h : (es.take n)[i]? = some e) : es[i]? = some e ∧ i < n := by
  rw [List.getElem?_take] at h
  split at h <;> simp_all

private theorem prefix_rf (a b c : A) (n : Nat) :
    ReadsFrom ((full a b c).take n) (restrict n source) := by
  constructor
  · rintro i j ⟨ij, _, jn⟩
    rcases ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, ⟨.write, true, (), b⟩, by simp [full, show 0 < n by omega],
        ⟨.read, true, (), b⟩, by simp [full, jn], rfl, rfl, rfl, rfl⟩
    · exact ⟨by decide, ⟨.write, false, (), a⟩, by simp [full, show 1 < n by omega],
        ⟨.read, true, (), a⟩, by simp [full, jn], rfl, rfl, rfl, rfl⟩
  · intro j r lookup kind
    obtain ⟨lookup, jn⟩ := prefix_lookup lookup
    rcases eligible lookup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases kind
    · cases kind
    · refine ⟨0, ⟨Or.inl ⟨rfl, rfl⟩, by omega, jn⟩, ?_⟩
      intro k h
      simpa [source] using h.1
    · cases kind
    · refine ⟨1, ⟨Or.inr ⟨rfl, rfl⟩, by omega, jn⟩, ?_⟩
      intro k h
      simpa [source] using h.1

private theorem prefix_wra (a b c : A) (n : Nat) :
    let es := (full a b c).take n
    (traceGraph es (restrict n source)).WRA (writeOn es) := by
  intro es
  have rf := prefix_rf a b c n
  have fwd := traceGraph_forward rf
  refine ⟨fwd.acyclic, ?_⟩
  rintro ⟨_, i, j, k, _, _, ij, jk, ik, _, _⟩
  have il := ij.forward fwd
  have jl := jk.forward fwd
  rcases ik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have eq : j = 1 := by omega
    subst j
    have jCannotReachTwo : ¬ Reach (join (programOrder es) (restrict n source)) 1 2 := by
      intro p
      cases p with
      | edge e =>
        rcases e with po | ⟨rs, _, _⟩
        · obtain ⟨_, e1, h1, e2, h2, same⟩ := po
          have h1 := (prefix_lookup (Option.mem_def.mp h1)).1
          have h2 := (prefix_lookup (Option.mem_def.mp h2)).1
          simp [full] at h1 h2
          subst_vars
          cases same
        · simp [source] at rs
      | tail p edge => have := p.forward fwd; have := fwd _ _ edge; omega
    exact jCannotReachTwo jk
  · have one_only : ∀ z, Reach (join (programOrder es) (restrict n source)) 1 z →
        z = 4 := by
      intro z p
      generalize eq : (1 : Nat) = start at p
      induction p with
      | edge e =>
        subst_vars
        rcases e with po | ⟨rs, _, _⟩
        · obtain ⟨lt, ev, he, ev', he', same⟩ := po
          have first := (prefix_lookup (Option.mem_def.mp he)).1
          have next := (prefix_lookup (Option.mem_def.mp he')).1
          simp [full] at first
          subst ev
          rcases eligible next with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
        · simpa [source] using rs
      | tail _ e ih =>
        have nxt := ih eq
        have lt := fwd _ _ e
        subst_vars
        rcases e with po | ⟨rs, _, _⟩
        · obtain ⟨_, _, _, ev, he, _⟩ := po
          rcases eligible (prefix_lookup (Option.mem_def.mp he)).1 with
            ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        · simp [source] at rs
    have eq := one_only j ij
    omega

/-- Every run has a valid WRA graph, with the intended source at each read. -/
theorem machine_wra (zero : A) {q : Nat} {xs : List (Input Bool Unit Bool A)}
    (path : Path machine machine.initial xs q) :
    ∃ rf, ReadsFrom (events (fun _ ↦ zero) xs) rf ∧
      (traceGraph (events (fun _ ↦ zero) xs) rf).WRA (writeOn (events (fun _ ↦ zero) xs)) := by
  obtain ⟨a, b, c, eq⟩ := events_prefix zero path
  rw [eq]
  exact ⟨restrict q source, prefix_rf a b c q, prefix_wra a b c q⟩

private theorem no_initial_live {a : Bool} : ¬ Live machine machine.initial a () := by
  change ¬ Live machine 0 a ()
  intro h
  cases h with
  | read e => cases e
  | back e predA h =>
    cases e
    cases h with
    | read e => cases e
    | back e predB h =>
      cases e
      cases a <;> simp_all [predecessor]

theorem preprocessing_passes :
    (¬ ∃ a x, Live machine machine.initial a x) ∧ ¬ MismatchUnsafe machine := by
  constructor
  · rintro ⟨a, ⟨⟩, h⟩
    exact no_initial_live h
  · rintro ⟨_, _, _, _, ⟨⟩, _, ⟨⟩, _, _, ne, _⟩
    exact ne rfl

/-- Proposition 3.9 fails even after successful preprocessing. -/
theorem algorithm2_counterexample :
    Unsafe ∧ (¬ ∃ a x, Live machine machine.initial a x) ∧ ¬ MismatchUnsafe machine ∧
      ∀ {q : Nat} {xs : List (Input Bool Unit Bool Nat)},
        Path machine machine.initial xs q →
        ∃ rf, ReadsFrom (events (fun _ ↦ 0) xs) rf ∧
          (traceGraph (events (fun _ ↦ 0) xs) rf).WRA (writeOn (events (fun _ ↦ 0) xs)) :=
  ⟨algorithm2_unsafe, preprocessing_passes.1, preprocessing_passes.2, machine_wra 0⟩

end RA.Figure11
