import RAFormalization.PSPACE.Converse
import RAFormalization.PSPACE.Finite

/-! The graph and machine statements of the reduction in Section 4.1. -/

namespace RA.PSPACE

variable {Alphabet A : Type} {n : Nat}

/-- A cycle in the graph of a run with pairwise distinct, positive writes. -/
def FreshCycle (D : Fin n → DFA Alphabet) (test : Graph Unit → Prop) : Prop :=
  ∃ (xs : List (In D Nat)), ∃ q rf,
    let es := events (fun _ ↦ 0) xs
    Path (dfarm D) (dfarm D).initial xs q ∧ FreshWrites 0 es ∧
      ReadsFrom es rf ∧ ¬ test (traceGraph es rf)

/-- The graph equivalence of Section 4.1. -/
theorem intersection_iff_RA_cycle (D : Fin n → DFA Alphabet) (nonempty : 0 < n) :
    IntersectionNonempty D ↔ FreshCycle D Graph.RA := by
  constructor
  · intro common
    obtain ⟨init, shift, out, p₁, p₂, p₃, es, writes, trace⟩ :=
      commonWord_has_output_run D nonempty common
    let rf : Rel := fun w r ↦ ∃ i : Fin n, w = 2 * (next i).val ∧ r = 2*n+1+i.val
    refine ⟨_, _, rf, (p₁.append p₂).append p₃, ?_⟩
    rw [trace]
    have valid : ReadsFrom (outputTrace es) rf := by
      simpa [outputTrace, rf, writes.length] using successor_readsFrom writes
    refine ⟨⟨?_, ?_⟩, valid, successor_output_cycle nonempty writes valid⟩
    · intro i j e f he hf wk wk' _ same
      have first := outputTrace_writeValue writes he wk
      have second := outputTrace_writeValue writes hf wk'
      omega
    · intro i e he wk
      rw [outputTrace_writeValue writes he wk]
      omega
  · rintro ⟨xs, q, rf, path, fresh, valid, cycle⟩
    exact cycle_implies_commonWord D nonempty 0 path fresh valid cycle

theorem intersection_iff_SRA_cycle (D : Fin n → DFA Alphabet) (nonempty : 0 < n) :
    IntersectionNonempty D ↔ FreshCycle D Graph.SRA := by
  rw [intersection_iff_RA_cycle D nonempty]
  have same : @Graph.RA Unit = @Graph.SRA Unit :=
    funext fun g ↦ propext g.ra_iff_sra_unit
  rw [same]

/-- Existence of the execution graph in Definition 3 for every initialized run. -/
def AllGraphs (D : Fin n → DFA Alphabet) (zero : A) : Prop :=
  ∀ {q xs}, Path (dfarm D) (dfarm D).initial xs q →
    ∃ rf, ReadsFrom (events (fun _ ↦ zero) xs) rf

/-- Definition 5 separates graph existence from acyclicity. -/
theorem modelsRA_iff (D : Fin n → DFA Alphabet) (nonempty : 0 < n)
    (zero : A) (fresh : Unbounded A) :
    (dfarm D).ModelsRA zero ↔ AllGraphs D zero ∧ ¬ IntersectionNonempty D := by
  constructor
  · intro safe
    refine ⟨?_, ?_⟩
    · intro q xs path
      obtain ⟨rf, valid, _⟩ := safe path
      exact ⟨rf, valid⟩
    · intro common
      have all := ((dfarm D).consistent_iff_all zero fresh (fun g _ ↦ g.RA)).mp safe
      exact commonWord_violates_RA D nonempty common (all Nat 0)
  · rintro ⟨graphs, empty⟩ q xs path
    have all := ((dfarm D).consistent_iff_all zero fresh (fun _ _ ↦ True)).mp (by
      intro u ys run
      obtain ⟨rf, valid⟩ := graphs run
      exact ⟨rf, valid, trivial⟩)
    obtain ⟨rf, valid, _⟩ := all (Nat × A) (0, zero) (path.tag 1)
    apply tagged_consistent_forget xs zero (fun g _ ↦ g.RA)
    refine ⟨rf, valid, ?_⟩
    apply Classical.byContradiction
    intro cycle
    apply empty
    apply cycle_implies_commonWord D nonempty (0, zero) (path.tag 1) _ valid cycle
    refine ⟨tagged_differentiated zero xs, ?_⟩
    intro j e he kind eq
    have positive := tagged_write_lower (fun _ ↦ (0, zero)) xs (n := 1)
      (List.mem_of_getElem? he) kind
    rw [eq] at positive
    exact Nat.not_lt_zero _ positive

theorem modelsSRA_iff (D : Fin n → DFA Alphabet) (nonempty : 0 < n)
    (zero : A) (fresh : Unbounded A) :
    (dfarm D).ModelsSRA zero ↔ AllGraphs D zero ∧ ¬ IntersectionNonempty D := by
  rw [← modelsRA_iff D nonempty zero fresh]
  constructor
  · intro safe q xs path
    obtain ⟨rf, valid, good⟩ := safe path
    exact ⟨rf, valid, good.toRA⟩
  · intro safe q xs path
    obtain ⟨rf, valid, good⟩ := safe path
    exact ⟨rf, valid, Graph.ra_iff_sra_unit _ |>.mp good⟩

end RA.PSPACE
