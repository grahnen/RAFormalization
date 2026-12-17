import RAFormalization.PSPACE.PrintedCoherence
import RAFormalization.WraPreprocessing

/-! A one-automaton instance of the SI TCS lower-bound construction.
The original alphabet is empty, so the one-state DFA accepts either just the
empty word or the empty language. The normalized DFA reads the termination
symbol and has a separate initial, final and rejecting sink state. -/

namespace RA.PSPACE

inductive DFAState where
  | start
  | final
  | sink
  deriving DecidableEq

/-- `Unit` names the single symbol `#` of the normalized alphabet. -/
def delta (acceptsEmpty : Bool) : DFAState → Unit → DFAState
  | .start, _ => if acceptsEmpty then .final else .sink
  | .final, _ | .sink, _ => .sink

/-- Non-emptiness of the intersection of this singleton family. -/
def CommonWord (acceptsEmpty : Bool) : Prop :=
  ∃ w : List Unit, w.foldl (delta acceptsEmpty) .start = .final

theorem accepting_has_common_word : CommonWord true := ⟨[()], rfl⟩

theorem rejecting_has_no_common_word : ¬ CommonWord false := by
  have stuck (w : List Unit) : w.foldl (delta false) .sink = .sink := by
    induction w with
    | nil => rfl
    | cons a w ih => exact ih
  rintro ⟨w, accepts⟩
  cases w with
  | nil => cases accepts
  | cons a w =>
    change w.foldl (delta false) .sink = .final at accepts
    rw [stuck] at accepts
    cases accepts

inductive Register where
  | dfa (q : DFAState)
  | nul
  deriving DecidableEq

inductive Thread where
  | dfa
  | nul
  deriving DecidableEq

inductive State where
  | initial
  | wroteStart
  | wroteFinal
  | wroteNul
  | main
  | letter
  | choose
  | selected (q : DFAState)
  | clearedOne (q : DFAState)
  | clearedBoth (q : DFAState)
  | roundDone
  | output
  | done

private abbrev silent : Op Thread Unit Register := .copy .nul .nul

/-- All transition targets in this normalized DFA are final or sink. The two
clears overwrite exactly the registers other than the destination. -/
private def other (acceptsEmpty : Bool) (q : DFAState) : DFAState :=
  if delta acceptsEmpty q () = .final then .sink else .final

inductive Edge (acceptsEmpty : Bool) : State → Op Thread Unit Register → State → Prop
  | start : Edge acceptsEmpty .initial (.write .dfa () (.dfa .start)) .wroteStart
  | final : Edge acceptsEmpty .wroteStart (.write .dfa () (.dfa .final)) .wroteFinal
  | nul : Edge acceptsEmpty .wroteFinal (.write .nul () .nul) .wroteNul
  | enterMain : Edge acceptsEmpty .wroteNul silent .main
  | chooseLetter : Edge acceptsEmpty .main silent .letter
  | enterRound : Edge acceptsEmpty .letter silent .choose
  | shift (q : DFAState) :
      Edge acceptsEmpty .choose (.copy (.dfa (delta acceptsEmpty q ())) (.dfa q)) (.selected q)
  | clearStart (q : DFAState) :
      Edge acceptsEmpty (.selected q) (.copy (.dfa .start) .nul) (.clearedOne q)
  | clearOther (q : DFAState) :
      Edge acceptsEmpty (.clearedOne q) (.copy (.dfa (other acceptsEmpty q)) .nul) (.clearedBoth q)
  | leaveRound (q : DFAState) : Edge acceptsEmpty (.clearedBoth q) silent .roundDone
  | nextRound : Edge acceptsEmpty .roundDone silent .main
  | enterOutput : Edge acceptsEmpty .main silent .output
  | read : Edge acceptsEmpty .output (.read .dfa () (.dfa .final)) .done

/-- For one DFA, its predecessor in the initialization ring is itself.
The paper's epsilon moves are represented by identity copies. -/
def dfarm (acceptsEmpty : Bool) : Machine State Thread Unit Register :=
  ⟨.initial, Edge acceptsEmpty⟩

/-- The sink register can still hold the initial value. Its only outgoing
DFA transition goes back to the sink, so it cannot supply an output read. -/
private def initialized : State → Register → Prop
  | .initial, _ => False
  | .wroteStart, r => r = .dfa .start
  | .wroteFinal, r => r = .dfa .start ∨ r = .dfa .final
  | _, r => r ≠ .dfa .sink

private theorem live_initialized {acceptsEmpty : Bool} {q : State} {r : Register}
    {x : Unit} (live : Live (dfarm acceptsEmpty) q r x) : initialized q r := by
  induction live with
  | read step =>
    change Edge acceptsEmpty _ _ _ at step
    cases step
    simp [initialized]
  | @back q s op a b x step pred _ ih =>
    change Edge acceptsEmpty _ _ _ at step
    cases step with
    | start =>
      have eq : a = .dfa .start := ih
      simp [predecessor, eq] at pred
    | final =>
      rcases ih with eq | eq
      · simpa [predecessor, eq, initialized] using pred.symm
      · simp [predecessor, eq] at pred
    | nul =>
      cases a with
      | nul => simp [predecessor] at pred
      | dfa p =>
        have eq : Register.dfa p = b := by simpa [predecessor] using pred
        subst b
        cases p <;> simp_all [initialized]
    | shift p =>
      change a ≠ .dfa .sink at ih
      change b ≠ .dfa .sink
      by_cases eq : a = .dfa (delta acceptsEmpty p ())
      · have src : Register.dfa p = b := by simpa [predecessor, eq] using pred
        subst b
        intro sink
        have pSink := Register.dfa.inj sink
        subst p
        exact ih eq
      · have same : a = b := by simpa [predecessor, eq] using pred
        exact same ▸ ih
    | clearStart p | clearOther p =>
      simp only [predecessor, Option.some.injEq] at pred
      split at pred
      · simp [← pred, initialized]
      · simpa [← pred, initialized] using ih
    | enterMain | chooseLetter | enterRound | leaveRound | nextRound | enterOutput =>
      have same : a = b := by cases a <;> simpa [silent, predecessor] using pred
      simpa [← same, initialized] using ih
    | read =>
      have same : a = b := by simpa [predecessor] using pred
      simpa [← same, initialized] using ih

/-- The obstruction is the coherence rule, even though every run of this
instance has a legal reads-from choice for every data domain. -/
theorem dfarm_models_printed_RA (acceptsEmpty : Bool) {A : Type} (zero : A) :
    (dfarm acceptsEmpty).ModelsRA zero := by
  have ok : Algorithm2.Preprocessed (dfarm acceptsEmpty) := by
    constructor
    · rintro ⟨r, x, live⟩
      exact live_initialized live
    · rintro ⟨_, _, _, _, y, _, x, _, _, ne, _⟩
      exact ne (Subsingleton.elim y x)
  intro q xs path
  obtain ⟨rf, valid⟩ := Algorithm2.Preprocessed.validGraphs ok A zero path
  exact traceRA_iff_readsFrom.mpr ⟨rf, tagged_rf_forget zero valid⟩

/-- The literal rule accepts the machine built from a DFA with empty language.
Thus the positive equivalence in the question fails on this instance. -/
theorem printed_equivalence_counterexample :
    (dfarm false).ModelsRA (0 : Nat) ∧ ¬ CommonWord false :=
  ⟨dfarm_models_printed_RA false 0, rejecting_has_no_common_word⟩

/-- With Figure 6 as displayed, even the polarity used in the paper's proof
fails. Its accepting example yields an RA-consistent machine. -/
theorem printed_hardness_counterexample :
    (dfarm true).ModelsRA (0 : Nat) ∧ CommonWord true :=
  ⟨dfarm_models_printed_RA true 0, accepting_has_common_word⟩

/-- The prose of Section 2.3.2 uses the updated program order and reads-from
relations for coherence. The existing `traceGraph` uses the displayed rule. -/
def proseGraph (es : List (Event T X A)) (rf : Rel) : Graph X :=
  let g := traceGraph es rf
  { g with co := g.updatedRequired (writeOn es) }

/-- Machine satisfaction under the updated coherence rule, with the same
initialized runs and reads-from choices as `Machine.ModelsRA`. -/
def ModelsProseRA {Q T X R A : Type} [DecidableEq R] (M : Machine Q T X R) (zero : A) : Prop :=
  ∀ {q xs}, Path M M.initial xs q →
    let es := events (fun _ ↦ zero) xs
    ∃ rf, ReadsFrom es rf ∧ (proseGraph es rf).RA

private def acceptingRun : List (Input Thread Unit Register Nat) :=
  [(.write .dfa () (.dfa .start), 1), (.write .dfa () (.dfa .final), 2),
   (.write .nul () .nul, 3), (silent, 0), (silent, 0), (silent, 0),
   (.copy (.dfa .final) (.dfa .start), 0), (.copy (.dfa .start) .nul, 0),
   (.copy (.dfa .sink) .nul, 0), (silent, 0), (silent, 0), (silent, 0),
   (.read .dfa () (.dfa .final), 0)]

private theorem accepting_path : Path (dfarm true) .initial acceptingRun .done := by
  refine .cons Edge.start ?_
  refine .cons Edge.final ?_
  refine .cons Edge.nul ?_
  refine .cons Edge.enterMain ?_
  refine .cons Edge.chooseLetter ?_
  refine .cons Edge.enterRound ?_
  refine .cons (Edge.shift .start) ?_
  refine .cons (Edge.clearStart .start) ?_
  refine .cons (Edge.clearOther .start) ?_
  refine .cons (Edge.leaveRound .start) ?_
  refine .cons Edge.nextRound ?_
  refine .cons Edge.enterOutput ?_
  exact .cons Edge.read (.nil _)

private def acceptingEvents : List (Event Thread Unit Nat) :=
  [⟨.write, .dfa, (), 1⟩, ⟨.write, .dfa, (), 2⟩, ⟨.write, .nul, (), 3⟩, ⟨.read, .dfa, (), 1⟩]

private theorem accepting_events : events (fun _ ↦ 0) acceptingRun = acceptingEvents := rfl

private theorem accepting_rf {rf : Rel} (valid : ReadsFrom acceptingEvents rf) : rf 0 3 := by
  obtain ⟨i, source, _⟩ := valid.2 3 ⟨.read, .dfa, (), 1⟩ rfl rfl
  obtain ⟨lt, w, hw, r, hr, _, _, _, value⟩ := valid.1 i 3 source
  have idx : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have eqRead : r = ⟨.read, .dfa, (), 1⟩ := Option.some.inj (Option.mem_def.mp hr).symm
  subst r
  rcases idx with rfl | rfl | rfl
  · exact source
  · have eqWrite : w = ⟨.write, .dfa, (), 2⟩ := Option.some.inj (Option.mem_def.mp hw).symm
    subst w
    simp at value
  · have eqWrite : w = ⟨.write, .nul, (), 3⟩ := Option.some.inj (Option.mem_def.mp hw).symm
    subst w
    simp at value

private theorem accepting_cycle {rf : Rel} (valid : ReadsFrom acceptingEvents rf) :
    ¬ (proseGraph acceptingEvents rf).RA := by
  let g := proseGraph acceptingEvents rf
  have po01 : g.po 0 1 :=
    ⟨by decide, ⟨.write, .dfa, (), 1⟩, rfl, ⟨.write, .dfa, (), 2⟩, rfl, rfl⟩
  have po13 : g.po 1 3 :=
    ⟨by decide, ⟨.write, .dfa, (), 2⟩, rfl, ⟨.read, .dfa, (), 1⟩, rfl, rfl⟩
  have co10 : g.co () 1 0 :=
    ⟨⟨⟨.write, .dfa, (), 2⟩, rfl, rfl, rfl⟩, ⟨⟨.write, .dfa, (), 1⟩, rfl, rfl, rfl⟩,
      by decide, 3, .edge (.inl po13), accepting_rf valid⟩
  exact fun safe ↦ safe.2 () 0 (.tail (.edge (.inl (.inl po01))) (.inr co10))

/-- With the coherence update from the prose, the common word `[#]`
gives a run with a cycle for every legal reads-from choice, as the
hardness proof claims. This refutes the positive equivalence for the prose
version too. The cycle also persists in any extension of its coherence. -/
theorem prose_equivalence_counterexample :
    CommonWord true ∧
    ∃ (q : State) (xs : List (Input Thread Unit Register Nat)),
      Path (dfarm true) (dfarm true).initial xs q ∧
      ¬ ∃ rf, ReadsFrom (events (fun _ ↦ 0) xs) rf ∧ (proseGraph (events (fun _ ↦ 0) xs) rf).RA := by
  refine ⟨accepting_has_common_word, .done, acceptingRun, accepting_path, ?_⟩
  rw [accepting_events]
  rintro ⟨rf, valid, safe⟩
  exact accepting_cycle valid safe

end RA.PSPACE
