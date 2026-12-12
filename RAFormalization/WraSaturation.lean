import RAFormalization.WraConcreteTimeline

/-! The fixed-point schedule in Algorithm 2 and its verified verdict. -/

namespace RA.Algorithm2

variable {Q T X R : Type} [DecidableEq R]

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

private theorem round_holds {M : Machine Q T X R} {key : Key Q T X R} {n : Nat}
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
    (covers : ∀ key, key ∈ keys) :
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
  exact ⟨n, fun key ↦ ⟨round_holds, all key (covers key)⟩⟩

/-- An Unsafe report using tuples discovered in round n. -/
def ReportsIn (M : Machine Q T X R) (n : Nat) : Prop :=
  ∃ (pre : List (Input T X R Unit)), ∃ q s t x a,
    Path M M.initial pre q ∧ M.edge q (.write t x a) s ∧
      (Round M n ⟨s, x, ⟨.hidden, a, .thread t⟩⟩ ∨
        Round M n ⟨s, x, ⟨.hidden, a, .register a⟩⟩ ∨
        Round M n ⟨s, x, ⟨.link, a, .register a⟩⟩)

theorem reports_iff_unsafe (M : Machine Q T X R) :
    (∃ n, ReportsIn M n) ↔ Unsafe M := by
  constructor
  · rintro ⟨n, pre, q, s, t, x, a, path, write, report⟩
    refine ⟨pre, q, s, t, x, a, path, write, ?_⟩
    rcases report with thread | reg | link
    · exact .inl (round_holds thread)
    · exact .inr (.inl (round_holds reg))
    · exact .inr (.inr (round_holds link))
  · rintro ⟨pre, q, s, t, x, a, path, write, fact⟩
    rcases fact with thread | reg | link
    · obtain ⟨n, found⟩ := (eventually_iff_holds (key := ⟨s, x, ⟨.hidden, a, .thread t⟩⟩)).mpr thread
      exact ⟨n, pre, q, s, t, x, a, path, write, .inl found⟩
    · obtain ⟨n, found⟩ := (eventually_iff_holds (key := ⟨s, x, ⟨.hidden, a, .register a⟩⟩)).mpr reg
      exact ⟨n, pre, q, s, t, x, a, path, write, .inr (.inl found)⟩
    · obtain ⟨n, found⟩ := (eventually_iff_holds (key := ⟨s, x, ⟨.link, a, .register a⟩⟩)).mpr link
      exact ⟨n, pre, q, s, t, x, a, path, write, .inr (.inr found)⟩

/-- The end-to-end verdict of revised Algorithm 2 after preprocessing:
every initialized run satisfies WRA exactly when no saturation round
reports Unsafe. -/
theorem modelsWRA_iff_no_report (M : Machine Q T X R) (valid : Preprocessed M) :
    (∀ (A : Type) (zero : A), M.ModelsWRA zero) ↔ ¬ ∃ n, ReportsIn M n :=
  (modelsWRA_iff_no_unsafe M valid).trans (not_congr (reports_iff_unsafe M).symm)

/-- On a finite tuple space the verified verdict can be read at a single
saturated round. -/
theorem modelsWRA_iff_no_saturated_report (M : Machine Q T X R)
    (valid : Preprocessed M) (keys : List (Key Q T X R)) (covers : ∀ key, key ∈ keys) :
    ∃ n, (∀ key, Round M n key ↔ key.Holds M) ∧
      ((∀ (A : Type) (zero : A), M.ModelsWRA zero) ↔ ¬ ReportsIn M n) := by
  obtain ⟨n, fixed⟩ := finite_saturation M keys covers
  have report : ReportsIn M n ↔ Unsafe M := by
    constructor
    · intro flag
      exact (reports_iff_unsafe M).mp ⟨n, flag⟩
    · rintro ⟨pre, q, s, t, x, a, path, write, thread | reg | link⟩
      · exact ⟨pre, q, s, t, x, a, path, write,
          .inl ((fixed ⟨s, x, ⟨.hidden, a, .thread t⟩⟩).mpr thread)⟩
      · exact ⟨pre, q, s, t, x, a, path, write,
          .inr (.inl ((fixed ⟨s, x, ⟨.hidden, a, .register a⟩⟩).mpr reg))⟩
      · exact ⟨pre, q, s, t, x, a, path, write,
          .inr (.inr ((fixed ⟨s, x, ⟨.link, a, .register a⟩⟩).mpr link))⟩
  exact ⟨n, fixed, (modelsWRA_iff_no_unsafe M valid).trans (not_congr report.symm)⟩

end RA.Algorithm2
