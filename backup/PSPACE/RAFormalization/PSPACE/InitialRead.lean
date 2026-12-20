import RAFormalization.PSPACE.DFAReduction

/-! The primed coherence rule does not repair the entire reduction. In the
first shifting round, an uninitialized DFA register can be chosen as a copy
source and moved to a final register. Under the no-initial-read convention,
this gives an inconsistent run even when the DFA languages are disjoint. -/

namespace RA.PSPACE.InitialRead

inductive Parity where
  | even
  | odd
  deriving DecidableEq

inductive Symbol where
  | letter
  | stop

inductive DFAState where
  | parity (p : Parity)
  | final
  | sink
  deriving DecidableEq

private def flip : Parity → Parity
  | .even => .odd
  | .odd => .even

/-- These DFAs recognize even and odd lengths over a unary alphabet,
followed by the termination symbol. Each has a unique final state. -/
def delta (accepting : Parity) : DFAState → Symbol → DFAState
  | .parity p, .letter => .parity (flip p)
  | .parity p, .stop => if p = accepting then .final else .sink
  | .final, _ | .sink, _ => .sink

def Accepts (accepting : Parity) (word : List Symbol) : Prop :=
  word.foldl (delta accepting) (.parity .even) = .final

private theorem stays_in_sink (p : Parity) (word : List Symbol) :
    word.foldl (delta p) .sink = .sink := by
  induction word with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> exact ih

theorem no_common_word : ¬ ∃ word, Accepts .odd word ∧ Accepts .even word := by
  suffices h : ∀ (word : List Symbol) (p : Parity),
      ¬ (word.foldl (delta .odd) (.parity p) = .final ∧
         word.foldl (delta .even) (.parity p) = .final) by
    rintro ⟨word, accepts⟩
    exact h word .even accepts
  intro word
  induction word with
  | nil =>
    rintro p ⟨accepted, _⟩
    cases accepted
  | cons a rest ih =>
    intro p
    cases a with
    | letter => exact ih (flip p)
    | stop =>
      rintro ⟨odd, even⟩
      cases p with
      | even =>
        change rest.foldl (delta .odd) .sink = .final at odd
        rw [stays_in_sink] at odd
        cases odd
      | odd =>
        change rest.foldl (delta .even) .sink = .final at even
        rw [stays_in_sink] at even
        cases even

inductive Thread where
  | dfa (p : Parity)
  | nul

inductive Register where
  | dfa (p : Parity) (q : DFAState)
  | nul
  deriving DecidableEq

inductive State where
  | initial
  | wroteEvenStart
  | wroteOddFinal
  | wroteOddStart
  | wroteEvenFinal
  | wroteNul
  | main
  | letter (a : Symbol)
  | choose (a : Symbol) (p : Parity)
  | shifted (a : Symbol) (p : Parity) (q : DFAState)
  | clearedFirst (a : Symbol) (p : Parity) (q : DFAState)
  | clearedSecond (a : Symbol) (p : Parity) (q : DFAState)
  | clearedThird (a : Symbol) (p : Parity) (q : DFAState)
  | roundDone
  | output
  | readOdd
  | done

private abbrev silent : Op Thread Unit Register := .copy .nul .nul

private def clearOrder : DFAState → DFAState × DFAState × DFAState
  | .parity .even => (.parity .odd, .final, .sink)
  | .parity .odd => (.parity .even, .final, .sink)
  | .final => (.parity .even, .parity .odd, .sink)
  | .sink => (.parity .even, .parity .odd, .final)

private def afterShift (a : Symbol) : Parity → State
  | .odd => .choose a .even
  | .even => .roundDone

inductive Edge : State → Op Thread Unit Register → State → Prop
  | oddFirst :
      Edge .initial (.write (.dfa .odd) () (.dfa .even (.parity .even))) .wroteEvenStart
  | oddSecond :
      Edge .wroteEvenStart (.write (.dfa .odd) () (.dfa .odd .final)) .wroteOddFinal
  | evenFirst :
      Edge .wroteOddFinal (.write (.dfa .even) () (.dfa .odd (.parity .even))) .wroteOddStart
  | evenSecond :
      Edge .wroteOddStart (.write (.dfa .even) () (.dfa .even .final)) .wroteEvenFinal
  | nul : Edge .wroteEvenFinal (.write .nul () .nul) .wroteNul
  | enterMain : Edge .wroteNul silent .main
  | chooseLetter (a : Symbol) : Edge .main silent (.letter a)
  | enterRound (a : Symbol) : Edge (.letter a) silent (.choose a .odd)
  | shift (a : Symbol) (p : Parity) (q : DFAState) :
      Edge (.choose a p) (.copy (.dfa p (delta p q a)) (.dfa p q)) (.shifted a p q)
  | clearFirst (a : Symbol) (p : Parity) (q : DFAState) :
      Edge (.shifted a p q) (.copy (.dfa p (clearOrder (delta p q a)).1) .nul)
        (.clearedFirst a p q)
  | clearSecond (a : Symbol) (p : Parity) (q : DFAState) :
      Edge (.clearedFirst a p q) (.copy (.dfa p (clearOrder (delta p q a)).2.1) .nul)
        (.clearedSecond a p q)
  | clearThird (a : Symbol) (p : Parity) (q : DFAState) :
      Edge (.clearedSecond a p q) (.copy (.dfa p (clearOrder (delta p q a)).2.2) .nul)
        (.clearedThird a p q)
  | leaveShift (a : Symbol) (p : Parity) (q : DFAState) :
      Edge (.clearedThird a p q) silent (afterShift a p)
  | nextRound : Edge .roundDone silent .main
  | enterOutput : Edge .main silent .output
  | outputOdd : Edge .output (.read (.dfa .odd) () (.dfa .odd .final)) .readOdd
  | outputEven : Edge .readOdd (.read (.dfa .even) () (.dfa .even .final)) .done

/-- The paper's three phases for the parity DFAs, with epsilon moves
represented by self-copies of the nil register. -/
def dfarm : Machine State Thread Unit Register := ⟨.initial, Edge⟩

private def shiftInputs (a : Symbol) (p : Parity) (q : DFAState) :
    List (Input Thread Unit Register Nat) :=
  let dst := delta p q a
  let clear := clearOrder dst
  [(.copy (.dfa p dst) (.dfa p q), 0), (.copy (.dfa p clear.1) .nul, 0),
   (.copy (.dfa p clear.2.1) .nul, 0), (.copy (.dfa p clear.2.2) .nul, 0), (silent, 0)]

private theorem shift_path (a : Symbol) (p : Parity) (q : DFAState) :
    Path dfarm (.choose a p) (shiftInputs a p q) (afterShift a p) :=
  .cons (Edge.shift a p q) (.cons (Edge.clearFirst a p q) (.cons (Edge.clearSecond a p q)
    (.cons (Edge.clearThird a p q) (.cons (Edge.leaveShift a p q) (.nil _)))))

private def ghostRun : List (Input Thread Unit Register Nat) :=
  [(.write (.dfa .odd) () (.dfa .even (.parity .even)), 1),
   (.write (.dfa .odd) () (.dfa .odd .final), 2),
   (.write (.dfa .even) () (.dfa .odd (.parity .even)), 3),
   (.write (.dfa .even) () (.dfa .even .final), 4), (.write .nul () .nul, 5),
   (silent, 0), (silent, 0), (silent, 0)] ++
  shiftInputs .stop .odd (.parity .odd) ++ shiftInputs .stop .even (.parity .even) ++
  [(silent, 0), (silent, 0), (.read (.dfa .odd) () (.dfa .odd .final), 0),
   (.read (.dfa .even) () (.dfa .even .final), 0)]

private theorem ghost_path : Path dfarm dfarm.initial ghostRun .done := by
  refine .cons Edge.oddFirst ?_
  refine .cons Edge.oddSecond ?_
  refine .cons Edge.evenFirst ?_
  refine .cons Edge.evenSecond ?_
  refine .cons Edge.nul ?_
  refine .cons Edge.enterMain ?_
  refine .cons (Edge.chooseLetter .stop) ?_
  refine .cons (Edge.enterRound .stop) ?_
  refine (shift_path .stop .odd (.parity .odd)).append ?_
  refine (shift_path .stop .even (.parity .even)).append ?_
  exact .cons Edge.nextRound (.cons Edge.enterOutput
    (.cons Edge.outputOdd (.cons Edge.outputEven (.nil _))))

private def ghostEvents : List (Event Thread Unit Nat) :=
  [⟨.write, .dfa .odd, (), 1⟩, ⟨.write, .dfa .odd, (), 2⟩,
   ⟨.write, .dfa .even, (), 3⟩, ⟨.write, .dfa .even, (), 4⟩,
   ⟨.write, .nul, (), 5⟩, ⟨.read, .dfa .odd, (), 0⟩, ⟨.read, .dfa .even, (), 1⟩]

private theorem ghost_events : events (fun _ ↦ 0) ghostRun = ghostEvents := rfl

private theorem ghost_write_value {i : Nat} {w : Event Thread Unit Nat}
    (found : ghostEvents[i]? = some w) (kind : w.kind = .write) : w.value = i + 1 := by
  have bound : i < 7 := (List.getElem?_eq_some_iff.mp found).1
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ghostEvents] at found <;> subst w <;> first | rfl | cases kind

private theorem ghost_differentiated : Differentiated ghostEvents := by
  intro i j w w' found found' kind kind' _ value
  rw [ghost_write_value found kind, ghost_write_value found' kind'] at value
  exact Nat.add_right_cancel value

private theorem ghost_no_readsFrom (rf : Rel) : ¬ ReadsFrom ghostEvents rf := by
  intro valid
  obtain ⟨i, source, _⟩ := valid.2 5 ⟨.read, .dfa .odd, (), 0⟩ rfl rfl
  obtain ⟨_, w, hw, r, hr, kind, _, _, value⟩ := valid.1 i 5 source
  have eqRead : r = ⟨.read, .dfa .odd, (), 0⟩ := Option.some.inj (Option.mem_def.mp hr).symm
  subst r
  change w.value = 0 at value
  have positive := ghost_write_value (Option.mem_def.mp hw) kind
  omega

/-- The first shifting round can guess the odd state of the odd DFA when
only its even state has been initialized. The resulting output has no source
write, independently of how coherence is generated. -/
theorem dfarm_has_unmatched_read :
    ∃ (q : State) (xs : List (Input Thread Unit Register Nat)),
      Path dfarm dfarm.initial xs q ∧ Differentiated (events (fun _ ↦ 0) xs) ∧
        ¬ ∃ rf, ReadsFrom (events (fun _ ↦ 0) xs) rf := by
  refine ⟨.done, ghostRun, ghost_path, ghost_events.symm ▸ ghost_differentiated, ?_⟩
  rintro ⟨rf, valid⟩
  exact ghost_no_readsFrom rf (ghost_events ▸ valid)

/-- Nonempty intersection is not equivalent to RA violation for the paper's
construction with the primed coherence rule and the no-initial-read convention. -/
theorem primed_reduction_counterexample :
    ¬ ((¬ ModelsProseRA dfarm (0 : Nat)) ↔ ∃ word, Accepts .odd word ∧ Accepts .even word) := by
  intro equivalence
  apply no_common_word
  apply equivalence.mp
  intro safe
  obtain ⟨_, _, path, _, noSource⟩ := dfarm_has_unmatched_read
  obtain ⟨rf, valid, _⟩ := safe path
  exact noSource ⟨rf, valid⟩

end RA.PSPACE.InitialRead
