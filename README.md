# Release-acquire formalization

This Lean 4 project formalizes selected results from *The complexity of verifying the
release-acquire semantics over register machines* (`SI_TCS_main_RA.pdf`). It uses Lean's
standard library and builds with `lake build` from this directory.

| Paper | Lean coverage |
| --- | --- |
| §2.1–2.4, Figures 4 and 6 | `Machine`, `Path`, `execute`, `events`, `ReadsFrom`, `traceGraph`, and the WRA, RA, and SRA graph predicates |
| Lemma 2.3 | `Path.tag`, `tagged_writes_unique`, `tagged_rf_unique`, and `tagged_consistent_forget` give the fresh-tag construction and its consistency transfer. Tags use the product data domain. |
| Propositions 3.3 and 3.4 | `ghost_unsafe_iff` and `mismatch_unsafe_iff` establish semantic correctness of the corrected backward rule closure. The executable fixed-point algorithms and time bounds are open. |
| Lemma 3.5 and Propositions 3.6–3.7 | `firstWraViolation` gives the earliest bad read and the ordered write/write/read witness for a well-formed trace. The result is stated on observable event prefixes, with copies omitted. |
| Lemmas 4.4 and 4.5 | `execute_map`, `readValues_map`, `tagged_rf_iff`, and `cut` establish the replay, source identification, and abstract suffix preservation used by these lemmas. The final guessed-event graph preservation statement remains open. |

Events are indexed by occurrence. Reads-from excludes initial writes, following the
paper's no-initial-read convention. The displayed coherence update and the update described in the prose are
distinguished in `Graph.lean`. See [paper errors](PAPER-ERRORS.md).

## Figure 9 counterexample

`Figure9.rule7_counterexample` verifies a machine whose only complete path writes register
`true`, copies it into register `false`, then reads register `false`. Rule 7 as printed
allows the read fact for `false` to propagate across that copy unchanged. The write to
`true` then leaves this fact untouched, so the printed rules flag the initial state even
though the read returns the value written to `true`.

The corrected transfer in `predecessor` follows the copy source when the tracked register
is the destination. Otherwise it preserves the tracked register. The same side condition is
used for the Figure 10 rules.

## Figure 11 counterexample

`Figure11.algorithm2_counterexample` refutes the soundness direction of Proposition 3.9.
The only maximal control path, with each write supplying a fresh value, is:

| Thread | Operation |
| --- | --- |
| B | Write x into b |
| A | Write x into a |
| B | Read x from b |
| B | Write x into b again |
| B | Read x from a |

The last read seeds a visible tuple for B by rule 1. The final write to b applies rule 4.
At the preceding read from b, the second branch of rule 6 produces `hidden(a)(a)(x)`.
Rule 7 then flags the write from A. The Lean proof uses only these printed rules.

The machine passes both preprocessing checks. Every run has a WRA-consistent graph.
In particular, the write from A has a happens-before edge to the final read, and no
happens-before path to either write from B. The read from b supplies no reads-from edge
from A. The second branch of rule 6 treats the read from b as evidence for a path from
the value in a. Removing that branch prevents this derivation.
The copy example below explains why Rule 5 also needs to change.

## Counterexample after restricting rule 6

`CopyAlias.patched_counterexample` checks the machine that writes x into a, copies a
into b, then reads x from b and from a. Both reads take their value from the only write,
so every run satisfies WRA. The machine passes guarded preprocessing. Rules 1 and 5 nevertheless
produce `hidden(a)(b)(x)` at the state after the copy. Rule 9 substitutes b by a and
produces `hidden(a)(a)(x)` before the copy, which triggers rule 7. This derivation uses
neither branch of rule 6. The corresponding ccchecker input is
`../ccchecker/examples/wra_rules/rule5_copy.rm`.

## Verified two-status WRA saturation

Rule 5 preserves the incoming status and Rule 6 uses only the same-register
branch. Only Rule 4 enters hidden. The [proof outline](WRA-correctness.md)
explains the transparency conventions and the [audit](WRA-rule-audit.md)
compares the earlier proposal.

[Algorithm2](RAFormalization/Algorithm2.lean) proves both copy examples.
`rejects_alias_false_positive` rules out a report for the one-write machine.
`unsafe_of_copy_read_write` covers the intervening write in
`../ccchecker/examples/wra_rules/rule5_copy_write.rm` as well as the
three-register example in `AliasCompleteness`.

[WraPreprocessing](RAFormalization/WraPreprocessing.lean) proves
`Algorithm2.modelsWRA_iff_pipeline` for every machine over an unbounded
data domain. All initialized runs satisfy WRA exactly when the guarded
preprocessing passes succeed and no saturation round reports Unsafe.
`Algorithm2.correct_after_printed` handles machines without self-copies
that pass the literal preprocessing rules. The printed preprocessing
rules themselves can reject safe machines.

[WraSaturation](RAFormalization/WraSaturation.lean) also proves a single
saturated round suffices on a finitely enumerated tuple space.
The correspondence with the Rust implementation, the runtime bound,
and the remaining appendix lemmas are open.

## PSPACE lower-bound construction

The Lean construction mechanizes the paper's initialization, shifting and
output phases for a singleton family of DFAs. With Figure 6's displayed
coherence update, both the accepting and rejecting instances satisfy RA.
The reachability test uses the graph before the read, so the new read has no
incoming edge in that graph. [DFA instances](RAFormalization/PSPACE/DFAReduction.lean)
· [Coherence proof](RAFormalization/PSPACE/PrintedCoherence.lean)

With the coherence update described in Section 2.3.2, the accepting instance
instead has a checked cycle. The output reads the first write, forcing the
second write before the first in coherence and closing the program-order cycle.
The paper's hardness proof therefore targets RA violation for nonempty
intersection.

The initialization phase prevents that equivalence under the no-initial-read
convention, even with the primed update. The even- and odd-length DFAs have
disjoint languages. The odd DFA's simulated first round can choose its
untouched odd-state register, copy the initial value into its final register,
and then read it. All five writes in the witness have distinct nonzero values,
so no reads-from relation exists. [Lean counterexample](RAFormalization/PSPACE/InitialRead.lean)

The repaired machine writes to the nil register first and silently copies its
value into the DFA registers. It then installs the two initialization tokens
per thread before shifting. The proof uses the primed coherence update and
normalizes arbitrary accepting sets with a fresh termination symbol.

For every nonempty family of DFAs, `dfarm_violates_RA_iff` proves that the
machine has an RA violation over natural-number payloads exactly when the DFAs
share a word. `dfarm_models_RA_iff` states the equivalent consistency result
for an empty intersection. `dfarm_wellFormed` verifies that an enumerated finite
alphabet gives a well-formed machine. [Repaired reduction](RAFormalization/PSPACE/Repaired/Machine.lean)
