import RAFormalization.Execution

/-! Consistency of initialized runs and machines, Definitions 5 and 6. -/

namespace RA

variable {Q T X R A : Type} [DecidableEq R]

/-- Definition 5 for an observable trace, under the paper's no-initial-read convention. -/
def TraceWRA (es : List (Event T X A)) : Prop :=
  ∃ rf, ReadsFrom es rf ∧ (traceGraph es rf).WRA (writeOn es)

/-- Definition 5 for all initialized runs over a specified data domain. -/
def Machine.ModelsWRA (M : Machine Q T X R) (zero : A) : Prop :=
  ∀ {q xs}, Path M M.initial xs q → TraceWRA (events (fun _ ↦ zero) xs)

/-- Definition 5 for RA and SRA, using the same graph choices as WRA. -/
def TraceRA (es : List (Event T X A)) : Prop :=
  ∃ rf, ReadsFrom es rf ∧ (traceGraph es rf).RA

def TraceSRA (es : List (Event T X A)) : Prop :=
  ∃ rf, ReadsFrom es rf ∧ (traceGraph es rf).SRA

def Machine.ModelsRA (M : Machine Q T X R) (zero : A) : Prop :=
  ∀ {q xs}, Path M M.initial xs q → TraceRA (events (fun _ ↦ zero) xs)

def Machine.ModelsSRA (M : Machine Q T X R) (zero : A) : Prop :=
  ∀ {q xs}, Path M M.initial xs q → TraceSRA (events (fun _ ↦ zero) xs)

/-- The tagged replay of an initialized run. The data domain stores the tag and the value. -/
def taggedEvents (zero : A) (xs : List (Input T X R A)) : List (Event T X (Nat × A)) :=
  events (fun _ ↦ (0, zero)) (tag 1 xs)

end RA
