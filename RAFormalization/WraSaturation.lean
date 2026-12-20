import RAFormalization.WraConcreteTimeline

/-! The fixed-point schedule in Algorithm 2. -/

namespace RA.Algorithm2

variable {Q T X R A : Type} [DecidableEq R]

structure Key (Q T X R : Type) where
  state : Q
  var : X
  summary : Summary T R

def Key.Holds (M : Machine Q T X R) (key : Key Q T X R) : Prop :=
  Fact M key.state key.summary.status key.summary.target key.summary.cursor key.var

def Seed (M : Machine Q T X R) (key : Key Q T X R) : Prop :=
  ∃ s t a, M.edge key.state (.read t key.var a) s ∧
    key.summary = ⟨.visible, a, .thread t⟩

def Transfer (M : Machine Q T X R) (before after : Key Q T X R) : Prop :=
  before.var = after.var ∧ ∃ op, M.edge before.state op after.state ∧
    Scan op before.var after.summary before.summary

/-- The initialized tuples, followed by simultaneous rounds of rule application. -/
def Round (M : Machine Q T X R) : Nat → Key Q T X R → Prop
  | 0 => Seed M
  | n + 1 => fun key ↦ Round M n key ∨
      ∃ later, Transfer M key later ∧ Round M n later

theorem round_mono {M : Machine Q T X R} {key : Key Q T X R} {n m : Nat}
    (order : n ≤ m) (found : Round M n key) : Round M m key := by
  induction order with
  | refl => exact found
  | step _ ih => exact Or.inl ih

theorem round_holds {M : Machine Q T X R} {key : Key Q T X R} {n : Nat}
    (found : Round M n key) : key.Holds M := by
  induction n generalizing key with
  | zero =>
    obtain ⟨s, t, a, read, eq⟩ := found
    unfold Key.Holds
    rw [eq]
    exact .seed read
  | succ n ih =>
    rcases found with found | ⟨later, ⟨sameVar, op, edge, rule⟩, found⟩
    · exact ih found
    · have old := ih found
      unfold Key.Holds at old ⊢
      rw [← sameVar] at old
      exact rule.fact edge old

private theorem scan_in_round {M : Machine Q T X R} {q ops finish x summary}
    (scan : ScanRun M q ops finish x summary) :
    ∃ n, Round M n ⟨q, x, summary⟩ := by
  induction scan with
  | seed read => exact ⟨0, _, _, _, read, rfl⟩
  | @step q op s x after before ops finish edge rule _ ih =>
    obtain ⟨n, found⟩ := ih
    exact ⟨n + 1, Or.inr ⟨⟨s, x, after⟩, ⟨rfl, op, edge, rule⟩, found⟩⟩

/-- The round-based fixed point derives exactly the inductive rule facts. -/
theorem eventually_iff_holds {M : Machine Q T X R} {key : Key Q T X R} :
    (∃ n, Round M n key) ↔ key.Holds M := by
  constructor
  · rintro ⟨_, found⟩
    exact round_holds found
  · intro fact
    obtain ⟨_, _, scan⟩ := fact_iff_scanRun.mp fact
    rcases key with ⟨q, x, ⟨status, a, cursor⟩⟩
    exact scan_in_round scan

/-- If the machine's tuple space has a finite enumeration, saturation
reaches a round containing every derivable tuple. -/
theorem finite_saturation (M : Machine Q T X R) (keys : List (Key Q T X R))
    (covers : ∀ key, key.Holds M → key ∈ keys) :
    ∃ n, ∀ key, Round M n key ↔ key.Holds M := by
  classical
  have collect (keys : List (Key Q T X R)) :
      ∃ bound, ∀ key ∈ keys, key.Holds M → Round M bound key := by
    induction keys with
    | nil => exact ⟨0, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | cons head tail ih =>
      obtain ⟨bound, lower⟩ := ih
      by_cases seen : head.Holds M
      · obtain ⟨n, found⟩ := eventually_iff_holds.mpr seen
        refine ⟨max bound n, ?_⟩
        intro key member holds
        rcases List.mem_cons.mp member with rfl | later
        · exact round_mono (Nat.le_max_right _ _) found
        · exact round_mono (Nat.le_max_left _ _) (lower _ later holds)
      · refine ⟨bound, ?_⟩
        intro key member holds
        rcases List.mem_cons.mp member with rfl | later
        · exact False.elim (seen holds)
        · exact lower _ later holds
  obtain ⟨n, all⟩ := collect keys
  exact ⟨n, fun key ↦ ⟨round_holds, fun h ↦ all key (covers key h) h⟩⟩

/-- A Rule 7 report using tuples that have been derived by round n. -/
def ReportsIn (M : Machine Q T X R) (n : Nat) (q : Q) : Prop :=
  ∃ s t x a, M.edge q (.write t x a) s ∧
    (Round M n ⟨s, x, ⟨.hidden, a, .thread t⟩⟩ ∨
      Round M n ⟨s, x, ⟨.hidden, a, .register a⟩⟩)

theorem eventually_reports_iff {M : Machine Q T X R} {q : Q} :
    (∃ n, ReportsIn M n q) ↔ FailureAt M q := by
  constructor
  · rintro ⟨n, s, t, x, a, write, thread | reg⟩
    · exact ⟨s, t, x, a, write, .inl (round_holds thread)⟩
    · exact ⟨s, t, x, a, write, .inr (round_holds reg)⟩
  · rintro ⟨s, t, x, a, write, thread | reg⟩
    · obtain ⟨n, found⟩ := (eventually_iff_holds (key := ⟨s, x, ⟨.hidden, a, .thread t⟩⟩)).mpr thread
      exact ⟨n, s, t, x, a, write, .inl found⟩
    · obtain ⟨n, found⟩ := (eventually_iff_holds (key := ⟨s, x, ⟨.hidden, a, .register a⟩⟩)).mpr reg
      exact ⟨n, s, t, x, a, write, .inr found⟩

theorem finite_reports (M : Machine Q T X R) (keys : List (Key Q T X R))
    (covers : ∀ key, key.Holds M → key ∈ keys) :
    ∃ n, ∀ q, ReportsIn M n q ↔ FailureAt M q := by
  obtain ⟨n, fixed⟩ := finite_saturation M keys covers
  refine ⟨n, fun q ↦ ?_⟩
  constructor
  · exact fun report ↦ eventually_reports_iff.mp ⟨n, report⟩
  · rintro ⟨s, t, x, a, write, thread | reg⟩
    · exact ⟨s, t, x, a, write, .inl ((fixed ⟨s, x, ⟨.hidden, a, .thread t⟩⟩).mpr thread)⟩
    · exact ⟨s, t, x, a, write, .inr ((fixed ⟨s, x, ⟨.hidden, a, .register a⟩⟩).mpr reg)⟩

/-- Section 3.5. After the graph-existence checks, the machine satisfies
WRA exactly when the hidden-read module reports no state. -/
theorem modelsWRA_iff_no_report (M : Machine Q T X R) (zero : A)
    (fresh : Unbounded A) (wf : M.WellFormed) (valid : ValidGraphs M) :
    M.ModelsWRA zero ↔ ¬ ∃ n q, ReportsIn M n q := by
  have rule7 : (∃ n q, ReportsIn M n q) ↔ Unsafe M := by
    rw [unsafe_iff_rule7 wf]
    constructor
    · rintro ⟨n, q, report⟩
      exact ⟨q, eventually_reports_iff.mp ⟨n, report⟩⟩
    · rintro ⟨q, flag⟩
      obtain ⟨n, report⟩ := eventually_reports_iff.mpr (show FailureAt M q from flag)
      exact ⟨n, q, report⟩
  exact (M.modelsWRA_iff_all zero fresh).trans
    ((modelsWRA_iff_no_unsafe M valid).trans (not_congr rule7.symm))

/-- The three run conditions of Section 3.2, with the hidden-read
condition computed by the fixed point of Algorithm 2. -/
theorem modelsWRA_iff_run_checks (M : Machine Q T X R) (zero : A)
    (fresh : Unbounded A) (wf : M.WellFormed) :
    M.ModelsWRA zero ↔ MatchingOrigins M ∧ ¬ ∃ n q, ReportsIn M n q := by
  constructor
  · intro safe
    have origins := ((M.modelsWRA_iff_run_conditions zero fresh).mp safe).1
    exact ⟨origins, (modelsWRA_iff_no_report M zero fresh wf origins.validGraphs).mp safe⟩
  · rintro ⟨origins, quiet⟩
    exact (modelsWRA_iff_no_report M zero fresh wf origins.validGraphs).mpr quiet

end RA.Algorithm2
