# DFA intersection · correspondence and missing steps

The reference is *The complexity of verifying the release-acquire semantics
over register machines*, SI TCS 2026, revision `4ffd51c`, §4.1, pp. 33–37.
Source paths below are relative to `RAFormalization/PSPACE/`.
The manuscript and the active reduction retain the initialization of Figure 13.

## Definitions 1–6 and Lemma 2.3

The [shared definition comparison](../WRA/missing.md#definitions-shared-by-both-proofs)
covers the state set, paths, numbered events, initial writes, generated
coherence edges, graph choices and fresh-value construction. In particular,
`../Execution.lean` proves that the prefix implementation of Figure 6
agrees with the relation used here. The reachability test uses **po′ ∪ rf′**,
and excludes the source write itself. There is no need for an alternative
coherence rule at this revision.

A register starts at zero. Following §2.3.1, a source must be an ordinary
write. The value of the nil register is the payload of an ordinary write on
a distinct thread. It is not the dummy initial event. These facts affect
whether a graph exists at all.

## §4.1 · Definition 7 and the construction

| Reference | Lean location and treatment | Why this is needed |
| --- | --- | --- |
| Definition 7, p. 33 | `DFA.lean`, `IntersectionNonempty`, uses a family indexed by `Fin n`. Paper k is Lean n. Each state space is `Fin size`, acceptance is Boolean, and the alphabet is shared. | The paper's common upper bound on DFA sizes is implicit in the finite family. No numerical bound is required for language membership. A finite alphabet enumeration is required by `dfarm_wellFormed`, not by the simulation lemmas. |
| Number of automata, pp. 33–34 | The equivalences use `0 < n`. Definition 7 itself permits the empty family in Lean. | The construction uses a cyclic successor and a cycle through the threads. At zero automata the intersection condition is vacuous and there are no DFA writes. The lower-bound construction needs positive k or a separate reduction of the zero case. |
| End marker, p. 34 | `transition` and `normalized_intersection` use `Option Alphabet`, a fresh accepting state and a rejecting sink. A further input after the accepting state leads to the sink. | These specify the full deterministic transition function left implicit by the notation L(D)#. A common accepted normalized word must end in exactly one marker. The proof uses a member of the nonempty family to recover its shape. |
| State numbering, pp. 34–36 | `DFAReduction.lean` uses zero-based thread indices and `previous` and `next` with inverse laws. The normalized start is the injected initial state, independent of its original numeric name. `shift a 0` starts the first DFA. `shift a n` is the return boundary called qₐ,₀ in the text. | The listed range, the modular subscript and the instruction to process all k DFAs must be read together. Successive boundaries process each automaton once and only then return to the main state. The labels are a reindexing. |
| Control states and ε steps | `Paths.lean` expands a nonempty block into one edge per operation. Interior positions are tagged by the block, including its guessed state. The state enumeration in `DFA.states` fixes a clearing order. All ε steps are nil self-copies. | The auxiliary state list specifies the effect of clearing every other register without fixing a unique ordering. The list contains the copy to the successor, one clear for each other state, then the return self-copy. `Program.path_invariant` also handles incomplete blocks. Unused state names are outside the reachable state set of Definition 1. |
| Figure 13 | `Initialization.lean`, `initPrefix` and `execute_initialization`, give the first write of i to the predecessor's start register and the second to i's final register. The nil write comes last. The forward witness uses values 2i+1, 2i+2, and 2n+1. | The chosen numbers keep all ordinary writes pairwise distinct and positive. They are witness payloads. The control graph permits arbitrary payloads. The converse handles arbitrary data domains. |

## Figure 14 and the converse

**Token invariant.** The informal description of a non-nil register is
insufficient to identify the simulated state. The second write also installs
a value before shifting. `Shifting.lean` therefore uses the specific
successor-thread first write as the token. `TokenAtState` gives a deliberate
successful simulation. `TokenDeterminesState` is an implication for arbitrary
guesses. A guess can lose a token. `roundWord` records the prefix of the
current round so that the proof can recover a single word shared by all DFAs.

**All prefixes.** The converse on p. 37 discusses the k outputs.
Definition 5 includes paths ending before or during output.
`Provenance.lean`, `classify_run`, handles prefixes inside blocks as well as
at their boundaries. Its `Origin` invariant tracks the initial value, local
second write, nil write and successor first write. Only the last alternative
forces the chosen DFA state. This invariant supplies the source classification
used implicitly on p. 37.

**Freshness.** `FreshWrites` in `Converse.lean` adds separation from zero to
the per-variable differentiation of §2.2. This is a hypothesis of the graph
converse. Without it a register still holding zero could match an unrelated
ordinary write of zero. `Correctness.lean` discharges freshness at machine
level by Lemma 2.3's tagged construction. Neither the machine definition
nor the definition of differentiation is strengthened.

**Cycle argument.** The paper follows the cycle to show that all threads
read the next thread's first write. `rank_co` and `ordered_output` prove the
contrapositive. Cut the cyclic order after any rejecting DFA. Order both
writes of each thread, then nil, then outputs. For b →pco a, inspect the
last edge of the path from b to the read of a. A final rf edge comes from a.
A final po edge comes from a local write. In both cases b ranks strictly
below a because b ≠ a. This also handles coherence generated through
nontrivial hb paths, local reads, incomplete output and one thread.
A strictly increasing rank excludes every cycle. The proof needs no separate
assumption that the cycle visits every thread.

## Theorem 4.3 · passing from graphs to machines

**Proved.** In `Correctness.lean`, `intersection_iff_RA_cycle` and
`intersection_iff_SRA_cycle` characterize existence of a fresh run with a
valid cyclic graph. The quantifier over graphs is explicit. For arbitrary
unbounded data domains `modelsRA_iff` and `modelsSRA_iff` characterize
machine consistency by the conjunction of `AllGraphs` and empty intersection.
The single-variable equivalence is proved in `Coherence.lean`.

**Missing inference on p. 37.** The converse starts from a violating run
and immediately chooses a cycle. A failure of graph construction also
violates Definition 5. After Figure 13, non-start, non-final state registers
can still contain zero. An arbitrary state guess can move that zero to a
final register. If every ordinary write was positive, the resulting read has
no source. Thus the unconditional implication from machine inconsistency
to a common word cannot be inferred. The archived Lean witness
[ReductionInitialRead.lean](ReductionInitialRead.lean) checks this against
the active machine. Its one DFA has an unreachable accepting state and empty
language. Guessing that state on the end marker copies zero into the
normalized final register.

**Where a manuscript correction would go.** In §4.1, before shifting, arrange
that each state register other than the installed start and final registers
contains the value from the nil write. This would require additional silent
copies in the construction and an invariant proving graph existence. Another
construction with a different initialization order is retained in the
historical material. No such copies or reordering appear in the active
machine. Changing the treatment of initial sources would also change §2.3
and the WRA problem.

**Remaining complexity claims.** `Finite.lean` establishes finite reachable
control and registers under a finite alphabet. A polynomial bound on the
encoding and construction cost, the hardness of the source language and
the complement step from nonemptiness to consistency are not mechanized.
No full claim of Theorem 4.3 or Theorems 4.1–4.2 follows here. The separate
`Abstraction.lean` contains value abstraction and a suffix cut related to
§4.2, Lemmas 4.4–4.5. These do not establish the space upper bound, the
reserved-event argument or Lemma 4.6 and are not dependencies of §4.1.
