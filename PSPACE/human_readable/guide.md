# Reading the DFA-intersection proof

Use the [overview](overview.md) to follow §4.1 in order. Start in
[Correctness.lean](../../RAFormalization/PSPACE/Correctness.lean) to see
the quantifiers. Lean's `∃ word, ∀ i` means **one word for the whole
family**. The word is chosen before the automaton index.

## Decode the construction

| Manuscript | Lean | Meaning |
| --- | --- | --- |
| k | `n` | Number of DFAs, positive in the reduction |
| θᵢ, θnul | `some i`, `none` | Ordinary and nil threads |
| x | `()` of type `Unit` | The only shared variable |
| bᵢ, aᵢ | `.dfa i (start (D i))`, `.dfa i final` | Start and final registers |
| rnul | `.nul` | Register written by the nil thread |
| # | `none` of type `Option Alphabet` | End marker |
| qmain | `.ready .main` | Boundary before a new letter or output |
| qₐ,₀ at round end | `.ready (.shift a n)` | Return to the main state |

Lean uses indices 0 through n − 1. In
[DFAReduction.lean](../../RAFormalization/PSPACE/DFAReduction.lean),
read the three fields of `program` together for one block. The fields
`source` and `target` are the endpoints. The list `ops` gives the
individual edges. `Program.Edge` in [Paths.lean](../../RAFormalization/PSPACE/Paths.lean)
makes their interior positions explicit.

## Follow one value around the cycle

Take two DFAs with indices 0 and 1. Call each thread's first and second
writes u and v. Immediately after initialization the observable events
are u₀, v₀, u₁, v₁ and nil. Register b₀ holds u₁'s value and b₁ holds
u₀'s. For an accepted word choose each DFA's actual state at every step,
including the end marker. Now a₀ holds u₁'s value and a₁ holds u₀'s.

Read `successor_output_cycle` in [Cycle.lean](../../RAFormalization/PSPACE/Cycle.lean).
Thread 0's output reads u₁, while v₀ precedes that output in program order.
Figure 6 adds v₀ →pco u₁. Thread 1 contributes v₁ →pco u₀. Insert
u₀ →po v₀ and u₁ →po v₁ to get the complete cycle. The proof by induction
uses the same pair of edges for each thread, then wraps to thread 0.

## Reverse the reasoning

1. Read `TokenAtState` and `TokenDeterminesState` in
   [Shifting.lean](../../RAFormalization/PSPACE/Shifting.lean).
   The first follows a deliberate choice. The second says what can be
   inferred **if** the token survives an arbitrary choice.
2. Read `Origin` and `OutputPrefix` in
   [Provenance.lean](../../RAFormalization/PSPACE/Provenance.lean).
   At output each surviving successor value identifies the state reached
   on the very same sequence of letters.
3. Follow [the ordering argument](converse.md). If one DFA rejects, its
   thread cannot read its successor's first write on a fresh valid trace.
   Put that thread last. The order prevents a cycle, even if the path
   stops before the final output.
4. Return to `intersection_iff_RA_cycle` and `modelsRA_iff`.
   The first quantifies over a witness with a graph. The second must
   supply a consistent graph for every initialized path. The conjunct
   `AllGraphs D zero` is precisely that existence obligation before
   consistency is checked. `Graph.ra_iff_sra_unit` transfers the result to SRA.

## Check the proof

Run `lake build RAFormalization.PSPACE.Correctness` at the repository root.
Inspect these statements in Lean.

```lean
import RAFormalization.PSPACE.Correctness
open RA.PSPACE
#check dfarm_wellFormed
#check initialized_commonWord_iff_final_tokens
#check intersection_iff_RA_cycle
#check intersection_iff_SRA_cycle
#check modelsRA_iff
#print axioms modelsSRA_iff
```
