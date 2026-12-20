import Std

/-! Execution-graph consistency and the first violating read (Section 3.3). -/

namespace RA

abbrev Rel := Nat → Nat → Prop

def join (r s : Rel) : Rel := fun a b ↦ r a b ∨ s a b

inductive Reach (r : Rel) : Rel where
  | edge : r a b → Reach r a b
  | tail : Reach r a b → r b c → Reach r a c

def Acyclic (r : Rel) : Prop := ∀ a, ¬ Reach r a a

theorem Reach.mono {r s : Rel} (h : ∀ a b, r a b → s a b) (p : Reach r a b) :
    Reach s a b := by
  induction p with
  | edge e => exact .edge (h _ _ e)
  | tail _ e ih => exact .tail ih (h _ _ e)

theorem Reach.trans {rel : Rel} (ab : Reach rel a b) (bc : Reach rel b c) :
    Reach rel a c := by
  induction bc with
  | edge e => exact .tail ab e
  | tail _ edge ih => exact .tail (ih ab) edge

def Forward (r : Rel) : Prop := ∀ a b, r a b → a < b

theorem Reach.forward {r : Rel} (h : Forward r) (p : Reach r a b) : a < b := by
  induction p with
  | edge e => exact h _ _ e
  | tail _ e ih => exact Nat.lt_trans ih (h _ _ e)

theorem Forward.acyclic {r : Rel} (h : Forward r) : Acyclic r :=
  fun a p ↦ Nat.lt_irrefl a (p.forward h)

def restrict (n : Nat) (r : Rel) : Rel := fun a b ↦ r a b ∧ a < n ∧ b < n

theorem Reach.restrict_target {r : Rel} (h : Forward r) (p : Reach r a b) (hb : b < n) :
    Reach (restrict n r) a b := by
  induction p with
  | edge e => exact .edge ⟨e, Nat.lt_trans (h _ _ e) hb, hb⟩
  | tail _ e ih =>
    have bound := Nat.lt_trans (h _ _ e) hb
    exact .tail (ih bound) ⟨e, bound, hb⟩

structure Graph (Var : Type) where
  po : Rel
  rf : Rel
  co : Var → Rel

def Graph.hb (g : Graph X) : Rel := Reach (join g.po g.rf)

/-- The WRA condition in Definition 4. -/
def Graph.WRA (g : Graph X) (writeOn : X → Nat → Prop) : Prop :=
  ¬ ∃ x w m r, writeOn x w ∧ writeOn x m ∧ g.hb w m ∧ g.hb m r ∧ g.rf w r

/-- Release-acquire checks the coherence constraints of each variable. -/
def Graph.RA (g : Graph X) : Prop :=
  ∀ x, Acyclic (join (join g.po g.rf) (g.co x))

/-- Strong release-acquire checks the union of all coherence constraints. -/
def Graph.SRA (g : Graph X) : Prop :=
  Acyclic (join (join g.po g.rf) (fun a b ↦ ∃ x, g.co x a b))

theorem Graph.SRA.toRA {g : Graph X} (h : g.SRA) : g.RA := by
  intro x a path
  apply h a
  exact path.mono fun _ _ e ↦ e.elim Or.inl (fun co ↦ Or.inr ⟨x, co⟩)

/-- Figure 6. The reachability test uses the prefix including the read. -/
def Graph.required (g : Graph X) (writeOn : X → Nat → Prop) (x : X) : Rel :=
  fun b a ↦ writeOn x b ∧ writeOn x a ∧ b ≠ a ∧
    ∃ c, b < c ∧ a < c ∧ g.rf a c ∧ Reach (restrict (c + 1) (join g.po g.rf)) b c

/-- On a forward graph, every path to a read is already in the prefix
ending at that read. -/
theorem Graph.required_iff {g : Graph X} {writeOn : X → Nat → Prop}
    (forward : Forward (join g.po g.rf)) :
    g.required writeOn x b a ↔
      writeOn x b ∧ writeOn x a ∧ b ≠ a ∧ ∃ r, g.hb b r ∧ g.rf a r := by
  constructor
  · rintro ⟨wb, wa, different, r, _, _, source, before⟩
    exact ⟨wb, wa, different, r, before.mono (fun _ _ e ↦ e.1), source⟩
  · rintro ⟨wb, wa, different, r, path, source⟩
    exact ⟨wb, wa, different, r, path.forward forward, forward _ _ (.inr source),
      source, path.restrict_target forward (Nat.lt_succ_self r)⟩

/-- Reads witnessing a WRA violation in the prefix of length n. -/
def Graph.BadPrefix (g : Graph X) (writeOn : X → Nat → Prop) (n : Nat) : Prop :=
  ∃ x a b c, c < n ∧ writeOn x a ∧ writeOn x b ∧
    Reach (restrict n (join g.po g.rf)) a b ∧
    Reach (restrict n (join g.po g.rf)) b c ∧ restrict n g.rf a c

theorem Graph.badPrefix_iff {g : Graph X} {writeOn : X → Nat → Prop}
    (fwd : Forward (join g.po g.rf)) :
    g.BadPrefix writeOn n ↔
      ∃ x a b c, c < n ∧ writeOn x a ∧ writeOn x b ∧ g.hb a b ∧ g.hb b c ∧ g.rf a c := by
  constructor
  · rintro ⟨x, a, b, c, hc, wa, wb, ab, bc, ac⟩
    exact ⟨x, a, b, c, hc, wa, wb, ab.mono (fun _ _ e ↦ e.1),
      bc.mono (fun _ _ e ↦ e.1), ac.1⟩
  · rintro ⟨x, a, b, c, hc, wa, wb, ab, bc, ac⟩
    have hb := Nat.lt_trans (bc.forward fwd) hc
    exact ⟨x, a, b, c, hc, wa, wb, ab.restrict_target fwd hb, bc.restrict_target fwd hc,
      ac, Nat.lt_trans (fwd _ _ (.inr ac)) hc, hc⟩

/-- Lemma 3.5 and the ordered graph pattern of Propositions 3.6 and 3.7. -/
theorem Graph.firstBadRead {g : Graph X} {writeOn : X → Nat → Prop}
    (fwd : Forward (join g.po g.rf)) (bad : g.BadPrefix writeOn n) :
    ∃ x a b c, a < b ∧ b < c ∧ c < n ∧ writeOn x a ∧ writeOn x b ∧
      g.hb a b ∧ g.hb b c ∧ g.rf a c ∧
      ∀ k, k ≤ c → ¬ g.BadPrefix writeOn k := by
  classical
  induction n with
  | zero =>
    obtain ⟨_, _, _, c, hc, _⟩ := bad
    exact False.elim (Nat.not_lt_zero c hc)
  | succ n ih =>
    by_cases prior : g.BadPrefix writeOn n
    · obtain ⟨x, a, b, c, ab, bc, hc, rest⟩ := ih prior
      exact ⟨x, a, b, c, ab, bc, Nat.lt_succ_of_lt hc, rest⟩
    · have iffPrefix (n : Nat) := g.badPrefix_iff (n := n) (writeOn := writeOn) fwd
      obtain ⟨x, a, b, c, hc, wa, wb, ab, bc, ac⟩ := (iffPrefix (n + 1)).mp bad
      have eq : c = n := by
        by_cases h : c = n
        · exact h
        · exfalso
          exact prior ((iffPrefix n).mpr ⟨x, a, b, c, by omega, wa, wb, ab, bc, ac⟩)
      refine ⟨x, a, b, c, ab.forward fwd, bc.forward fwd, hc, wa, wb, ab, bc, ac, ?_⟩
      intro k hk earlier
      obtain ⟨y, d, e, f, hf, wd, we, de, ef, df⟩ := (iffPrefix k).mp earlier
      exact prior ((iffPrefix n).mpr ⟨y, d, e, f, by omega, wd, we, de, ef, df⟩)

end RA
