import RAFormalization.WraPreprocessing

/-! Proposition 3.2. The first two conditions concern prefixes ending in
a read. The third tests the graphs of differentiated runs (Lemma 2.3). -/

namespace RA

variable {Q T X R A : Type} [DecidableEq R]

def Op.assigns (a : R) : Op T X R → Prop
  | .write _ _ dst | .copy dst _ => a = dst
  | .read .. => False

/-- Section 3.2.1. A read of a register with no prior input or copy to it. -/
def GhostRead (M : Machine Q T X R) : Prop :=
  ∃ (pre : List (Input T X R Unit)), ∃ q s t x a,
    Path M M.initial pre q ∧ M.edge q (.read t x a) s ∧
      ¬ ∃ step ∈ pre, step.1.assigns a

/-- Condition 2. At each read of x the value held in a was written on x. -/
def PriorWrite (M : Machine Q T X R) (zero : A) : Prop :=
  ∀ {q s t x a} {pre : List (Input T X R A)}, Path M M.initial pre q →
    M.edge q (.read t x a) s →
    ∃ w ∈ events (fun _ ↦ zero) pre, w.kind = .write ∧ w.var = x ∧
      w.value = replay (fun _ ↦ zero) pre a

/-- Condition 3 with the differentiated-run convention of Section 2.4. -/
def NoHiddenRead (M : Machine Q T X R) (zero : A) : Prop :=
  ∀ {q xs}, Path M M.initial xs q → Differentiated (events (fun _ ↦ zero) xs) →
    ∀ rf, ReadsFrom (events (fun _ ↦ zero) xs) rf →
      (traceGraph (events (fun _ ↦ zero) xs) rf).WRA (writeOn (events (fun _ ↦ zero) xs))

private theorem unassigned_origin {pre : List (Input T X R Unit)} {a : R}
    (unassigned : ¬ ∃ step ∈ pre, step.1.assigns a) : origin pre a = some a := by
  induction pre with
  | nil => rfl
  | cons step tail ih =>
    have rest := ih (fun ⟨s, mem, h⟩ ↦ unassigned ⟨s, List.mem_cons_of_mem _ mem, h⟩)
    have head : ¬ step.1.assigns a := fun h ↦ unassigned ⟨step, List.mem_cons_self, h⟩
    rcases step with ⟨op, v⟩
    cases op <;> simp only [Op.assigns] at head <;> simp [origin, rest, predecessor, head]

theorem GhostRead.initialOrigin {M : Machine Q T X R} (h : GhostRead M) :
    ReadsInitialOrigin M := by
  obtain ⟨pre, q, s, t, x, a, path, read, unassigned⟩ := h
  exact ⟨a, x, live_iff.mpr ⟨pre, q, s, t, a, path, read, unassigned_origin unassigned⟩⟩

theorem Machine.ModelsWRA.priorWrite {M : Machine Q T X R} {zero : A}
    (safe : M.ModelsWRA zero) : PriorWrite M zero := by
  intro q s t x a pre path read
  let es := events (fun _ ↦ zero) pre
  let r : Event T X A := ⟨.read, t, x, replay (fun _ ↦ zero) pre a⟩
  obtain ⟨rf, valid, _⟩ := safe (path.append (.cons (v := zero) read (.nil _)))
  rw [events_append] at valid
  change ReadsFrom (es ++ [r]) rf at valid
  have last : (es ++ [r])[es.length]? = some r := List.getElem?_concat_length
  obtain ⟨i, edge, _⟩ := valid.2 _ _ last rfl
  obtain ⟨earlier, w, hw, e, he, kind, _, var, val⟩ := valid.1 _ _ edge
  have same := Option.some.inj ((Option.mem_def.mp he).symm.trans last)
  subst e
  rw [List.getElem?_append_left earlier] at hw
  exact ⟨w, List.mem_of_getElem? hw, kind, var, val⟩

/-- Extend a supported prefix, invoking Condition 2 at each read. -/
theorem PriorWrite.graph {M : Machine Q T X R} {zero : A} (prior : PriorWrite M zero)
    {q xs} (path : Path M M.initial xs q) :
    ∃ rf, ReadsFrom (events (fun _ ↦ zero) xs) rf := by
  let mem : R → A := fun _ ↦ zero
  have extend {s u : Q} {ys : List (Input T X R A)} (suffixPath : Path M s ys u)
      (pre : List (Input T X R A)) (before : Path M M.initial pre s)
      (ok : Supported (events mem pre)) : Supported (events mem (pre ++ ys)) := by
    induction suffixPath generalizing pre with
    | nil => simpa
    | @cons s t u op v tail edge _ ih =>
      rw [show pre ++ (op, v) :: tail = (pre ++ [(op, v)]) ++ tail by simp]
      apply ih _ (before.append (.cons edge (.nil _)))
      rw [events_append]
      cases op with
      | read => exact ok.snoc _ (fun _ ↦ prior before edge)
      | write => exact ok.snoc _ (by intro h; cases h)
      | copy => simpa [events]
  exact (extend path [] (.nil _) (by simp [Supported, events])).graph

/-- Proposition 3.2, in the order of its three clauses. -/
theorem Machine.modelsWRA_iff_three_conditions (M : Machine Q T X R) (zero : A)
    (fresh : Unbounded A) :
    M.ModelsWRA zero ↔ ¬ GhostRead M ∧ PriorWrite M zero ∧ NoHiddenRead M zero := by
  constructor
  · intro safe
    have matching := ((M.modelsWRA_iff_run_conditions zero fresh).mp safe).1
    refine ⟨fun ghost ↦ matching.1 ghost.initialOrigin, safe.priorWrite, ?_⟩
    intro q xs path diff rf valid
    obtain ⟨chosen, good, consistent⟩ := safe path
    rwa [good.unique valid diff] at consistent
  · rintro ⟨_, prior, acyclic⟩
    apply (M.modelsWRA_iff_differentiated zero fresh).mpr
    intro q xs path diff
    obtain ⟨rf, valid⟩ := prior.graph path
    exact ⟨rf, valid, acyclic path diff rf valid⟩

end RA
