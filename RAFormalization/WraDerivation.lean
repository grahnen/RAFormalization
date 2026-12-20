import RAFormalization.Algorithm2

/-! A path-indexed presentation of Figure 11. This makes the suffix
shared by all obligations in one saturation derivation explicit. -/

namespace RA.Algorithm2

variable {Q T X R : Type} [DecidableEq R]

/-- A rule derivation indexed by the concrete control suffix it selects. -/
inductive ScanRun (M : Machine Q T X R) :
    Q → List (Input T X R Unit) → Q → X → Summary T R → Prop
  | seed :
      M.edge q (.read t x a) s →
      ScanRun M q [(.read t x a, ())] s x ⟨.visible, a, .thread t⟩
  | step :
      M.edge q op s → Scan op x after before → ScanRun M s ops finish x after →
      ScanRun M q ((op, ()) :: ops) finish x before

theorem ScanRun.path {M : Machine Q T X R} {q ops finish x fact}
    (run : ScanRun M q ops finish x fact) : Path M q ops finish := by
  induction run with
  | seed edge => exact .cons edge (.nil _)
  | step edge _ _ ih => exact .cons edge ih

theorem Scan.fact {M : Machine Q T X R} {q s op x after before}
    (scan : Scan op x after before) (edge : M.edge q op s)
    (fact : Fact M s after.status after.target after.cursor x) :
    Fact M q before.status before.target before.cursor x := by
  exact .step edge scan fact

theorem ScanRun.fact {M : Machine Q T X R} {q ops finish x fact}
    (run : ScanRun M q ops finish x fact) : Fact M q fact.status fact.target fact.cursor x := by
  induction run with
  | seed edge => exact .seed edge
  | step edge scan _ ih => exact scan.fact edge ih

/-- The final read is in the very suffix used by the derivation. Its source
register is traced back to the first register of the summary. -/
theorem ScanRun.target {M : Machine Q T X R} {q ops finish x fact}
    (run : ScanRun M q ops finish x fact) :
    ∃ (body : List (Input T X R Unit)), ∃ t a,
      ops = body ++ [(.read t x a, ())] ∧ origin body a = some fact.target := by
  induction run with
  | seed _ => exact ⟨[], _, _, rfl, rfl⟩
  | step edge scan _ ih =>
    obtain ⟨body, t, a, rfl, orig⟩ := ih
    exact ⟨_ :: body, t, a, rfl, by
      simpa [origin, orig] using scan.target_predecessor⟩

/-- A register cursor has a selected read in the same suffix as the final
read. Before that selected read, the register's value follows the cursor. -/
theorem ScanRun.cursor {M : Machine Q T X R} {q ops finish x fact}
    (run : ScanRun M q ops finish x fact) :
    ∀ {b}, fact.cursor = .register b →
      ∃ (prefixOps suffixOps : List (Input T X R Unit)), ∃ t y a,
        ops = prefixOps ++ (.read t y a, ()) :: suffixOps ∧ origin prefixOps a = some b := by
  induction run with
  | seed _ =>
    intro _ eq
    cases eq
  | @step q op s x after before ops finish edge scan later ih =>
    cases scan with
    | differentRead =>
      rintro _ ⟨⟩
      exact ⟨[], ops, _, _, _, rfl, rfl⟩
    | differentWrite =>
      intro _ eq
      cases eq
    | intermediate =>
      intro _ eq
      cases eq
    | pending =>
      rintro _ ⟨⟩
      exact ⟨[], ops, _, _, _, rfl, rfl⟩
    | sameSource =>
      rintro _ ⟨⟩
      exact ⟨[], ops, _, _, _, rfl, rfl⟩
    | readTransparent =>
      intro b eq
      obtain ⟨pre, post, t, y, a, rfl, orig⟩ := ih eq
      exact ⟨_ :: pre, post, t, y, a, rfl, by simp [origin, orig, predecessor]⟩
    | writeTransparent ne safe =>
      rintro b ⟨⟩
      obtain ⟨pre, post, t, y, a, rfl, orig⟩ := ih rfl
      have registerNe : b ≠ _ := fun eq ↦ safe (congrArg Cursor.register eq)
      exact ⟨_ :: pre, post, t, y, a, rfl, by simp [origin, orig, predecessor, registerNe]⟩
    | copyThread =>
      intro _ eq
      cases eq
    | copyRegister =>
      rintro _ ⟨⟩
      obtain ⟨pre, post, t, y, a, rfl, orig⟩ := ih rfl
      exact ⟨_ :: pre, post, t, y, a, rfl, by simp [origin, orig, predecessor, copyRegister]⟩

/-- Rule derivability is equivalent to scanning a single control suffix. -/
theorem fact_iff_scanRun {M : Machine Q T X R} {q status a cursor x} :
    Fact M q status a cursor x ↔
      ∃ ops finish, ScanRun M q ops finish x ⟨status, a, cursor⟩ := by
  constructor
  · intro fact
    induction fact with
    | seed edge => exact ⟨_, _, .seed edge⟩
    | step edge scan _ ih =>
      obtain ⟨_, _, run⟩ := ih
      exact ⟨_, _, .step edge scan run⟩
  · rintro ⟨_, _, run⟩
    exact run.fact

end RA.Algorithm2
