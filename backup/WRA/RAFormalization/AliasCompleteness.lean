import RAFormalization.Trace

/-! A WRA violation in which the first hop from the source write uses a copied value. -/

namespace RA.AliasCompleteness

inductive Edge : Nat → Op Bool Unit (Fin 3) → Nat → Prop
  | source : Edge 0 (.write false () 0) 1
  | copy : Edge 1 (.copy 1 0) 2
  | bridge : Edge 2 (.read true () 1) 3
  | intermediate : Edge 3 (.write true () 2) 4
  | final : Edge 4 (.read true () 0) 5

def machine : Machine Nat Bool Unit (Fin 3) := ⟨0, Edge⟩

def inputs : List (Input Bool Unit (Fin 3) Nat) :=
  [(.write false () 0, 1), (.copy 1 0, 0), (.read true () 1, 0),
    (.write true () 2, 2), (.read true () 0, 0)]

theorem run : Path machine machine.initial inputs 5 :=
  .cons Edge.source (.cons Edge.copy (.cons Edge.bridge
    (.cons Edge.intermediate (.cons Edge.final (.nil 5)))))

private def trace : List (Event Bool Unit Nat) :=
  events (fun _ ↦ 0) inputs

private theorem trace_eq : trace =
    [⟨.write, false, (), 1⟩, ⟨.read, true, (), 1⟩,
      ⟨.write, true, (), 2⟩, ⟨.read, true, (), 1⟩] := rfl

private theorem source_of_read {rf : Rel} (wellFormed : ReadsFrom trace rf)
    (j : Nat) (read : trace[j]? = some ⟨.read, true, (), 1⟩) :
    rf 0 j := by
  obtain ⟨i, edge, _⟩ := wellFormed.2 j _ read rfl
  obtain ⟨_, w, hw, r, hr, wk, _, _, val⟩ := wellFormed.1 i j edge
  have er := Option.some.inj (read.symm.trans (Option.mem_def.mp hr))
  subst r
  have hw := Option.mem_def.mp hw
  rw [trace_eq] at hw
  rcases i with _ | (_ | (_ | (_ | i)))
  · exact edge
  · simp at hw
    subst w
    cases wk
  · simp at hw
    subst w
    cases val
  · simp at hw
    subst w
    cases wk
  · simp at hw

/-- Every well-formed graph for this run violates WRA, regardless of source choices. -/
theorem violates_wra {rf : Rel} (wellFormed : ReadsFrom trace rf) :
    ¬ (traceGraph trace rf).WRA (writeOn trace) := by
  intro h
  have rf₁ : rf 0 1 := source_of_read wellFormed 1 rfl
  have rf₃ : rf 0 3 := source_of_read wellFormed 3 rfl
  have po₁₂ : programOrder trace 1 2 :=
    ⟨by decide, _, rfl, _, rfl, rfl⟩
  have po₂₃ : programOrder trace 2 3 :=
    ⟨by decide, _, rfl, _, rfl, rfl⟩
  exact h.2 ⟨(), 0, 2, 3, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
    .tail (.edge (.inr rf₁)) (.inl po₁₂), .edge (.inl po₂₃), rf₃⟩

/-- The graph has a valid reads-from relation, so the violation is genuinely WRA. -/
theorem well_formed : ∃ rf, ReadsFrom trace rf := by
  refine ⟨fun i j ↦ i = 0 ∧ (j = 1 ∨ j = 3), ?_, ?_⟩
  · rintro i j ⟨rfl, rfl | rfl⟩ <;> exact ⟨by decide, _, rfl, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro j r lookup kind
    rw [trace_eq] at lookup
    rcases j with _ | (_ | (_ | (_ | j)))
    · simp at lookup
      subst r
      cases kind
    · exact ⟨0, ⟨rfl, Or.inl rfl⟩, fun _ h ↦ h.1⟩
    · simp at lookup
      subst r
      cases kind
    · exact ⟨0, ⟨rfl, Or.inr rfl⟩, fun _ h ↦ h.1⟩
    · simp at lookup

end RA.AliasCompleteness
