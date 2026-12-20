import Std

/-! DFA intersection non-emptiness and the common termination symbol of Section 4.1. -/

namespace RA.PSPACE

structure DFA (Alphabet : Type) where
  size : Nat
  initial : Fin size
  step : Fin size → Alphabet → Fin size
  accept : Fin size → Bool

def DFA.Accepts (D : DFA Alphabet) (w : List Alphabet) : Prop :=
  D.accept (w.foldl D.step D.initial) = true

/-- Definition 7. The input family can have different numbers of states. -/
def IntersectionNonempty {Alphabet : Type} {n : Nat} (D : Fin n → DFA Alphabet) : Prop :=
  ∃ word, ∀ i, (D i).Accepts word

abbrev DState (D : DFA Alphabet) := Sum (Fin D.size) Bool
abbrev final : DState D := .inr true
abbrev sink : DState D := .inr false
abbrev start (D : DFA Alphabet) : DState D := .inl D.initial

def transition (D : DFA Alphabet) : DState D → Option Alphabet → DState D
  | .inl q, some a => .inl (D.step q a)
  | .inl q, none => if D.accept q then final else sink
  | .inr _, _ => sink

def run (D : DFA Alphabet) (w : List (Option Alphabet)) : DState D := w.foldl (transition D) (start D)

theorem run_snoc (D : DFA Alphabet) (w : List (Option Alphabet)) (a : Option Alphabet) :
    run D (w ++ [a]) = transition D (run D w) a := by simp [run, List.foldl_append]

/-- One common terminal-marker encoding is shared by all automata. -/
theorem normalized_intersection {Alphabet : Type} {n : Nat} (D : Fin n → DFA Alphabet) (hn : 0 < n) :
    (∃ w, ∀ i, run (D i) w = final) ↔ ∃ w, ∀ i, (D i).Accepts w := by
  have encoded (d : DFA Alphabet) (w : List Alphabet) (q : Fin d.size) :
      (w.map some).foldl (transition d) (.inl q) = .inl (w.foldl d.step q) := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => exact ih (d.step q a)
  have final_iff (d : DFA Alphabet) (w : List Alphabet) :
      run d (w.map some ++ [none]) = final ↔ d.Accepts w := by
    rw [run_snoc, run, encoded]
    simp [DFA.Accepts, transition]
  have shape (d : DFA Alphabet) (q : Fin d.size) (w : List (Option Alphabet))
      (h : w.foldl (transition d) (.inl q) = final) : ∃ u : List Alphabet, w = u.map some ++ [none] := by
    have stuck (rest : List (Option Alphabet)) : rest.foldl (transition d) sink = sink := by
      induction rest with
      | nil => rfl
      | cons a rest ih => exact ih
    induction w generalizing q with
    | nil => cases h
    | cons a rest ih =>
      cases a with
      | some a =>
        obtain ⟨u, eq⟩ := ih (d.step q a) h
        exact ⟨a :: u, by simp [eq]⟩
      | none =>
        cases rest with
        | nil => exact ⟨[], rfl⟩
        | cons b rest =>
          have eq : transition d (transition d (.inl q) none) b = sink := by
            cases hq : d.accept q <;> simp [transition,hq]
          change rest.foldl (transition d) (transition d (transition d (.inl q) none) b) = final at h
          rw [eq, stuck] at h
          cases h
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨u, rfl⟩ := shape (D ⟨0,hn⟩) _ w (h ⟨0,hn⟩)
    exact ⟨u, fun i => (final_iff (D i) u).mp (h i)⟩
  · rintro ⟨w, h⟩
    exact ⟨w.map some ++ [none], fun i => (final_iff (D i) w).mpr (h i)⟩

def DFA.states (d : DFA Alphabet) : List (DState d) :=
  final :: sink :: (List.finRange d.size).map Sum.inl

theorem DFA.mem_states (q : DState d) : q ∈ d.states := by
  cases q with
  | inl q =>
    have hm : q ∈ List.finRange d.size := List.mem_ofFn.mpr ⟨q,rfl⟩
    simp [DFA.states, hm]
  | inr b => cases b <;> simp [DFA.states]

end RA.PSPACE
