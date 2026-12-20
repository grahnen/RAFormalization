# Correctness of the WRA algorithm

The main result is [Proposition 3.9](../../RAFormalization/WraSaturation.lean)
for the hidden-read module. Given a well-formed machine over an unbounded
domain and a reads-from graph for every tagged run, the machine satisfies WRA
if and only if Algorithm 2 reports no state. The graph-existence premise is
explicit in `Algorithm2.modelsWRA_iff_no_report`. The [reading guide](guide.md)
works through Example 3.8 from the last read back to the reporting write.

## §2.1–2.4 · Machines, graphs and consistency

[Runs and graphs](runs-and-graphs.md) follows Definitions 1–6 and Figures 4,
6 and 7. A copy updates a register silently. A read needs an earlier ordinary
write on the same variable with the same value. Lemma 2.3 is proved by
[`Machine.modelsWRA_iff_differentiated`](../../RAFormalization/Differentiation.lean).
The finite encoding keeps the distinguished zero and stays in the same domain.

## §3 · Theorem 3.1

The paper states a polynomial time bound for the three modules together.
The proofs below address their logical conditions and fixed point.

## §3.1 · Proposition 3.2

[`Machine.modelsWRA_iff_three_conditions`](../../RAFormalization/WraConditions.lean)
proves the following conjunction in the paper's order.

1. A write or copy previously targeted each register that is read.
2. An earlier write on the read variable supplied a value equal to the
   current register value.
3. In each differentiated run with a graph, no same-variable write lies
   strictly between a source and its read in happens-before order.

The first two clauses range over all initialized prefixes. For the third,
Lemma 2.3 permits restriction to differentiated runs. The first clause
concerns assignments to the register itself. Following the value back through
copies is a separate argument.

## §3.2 · Propositions 3.3 and 3.4

[Preprocessing](preprocessing.md) describes Figures 9 and 10. Lean represents
both rule sets. For machines without self-copies, `GhostRead.detected`
and `MismatchUnsafe.detected` prove that the respective branches report
the reads in question. Under the same restriction, passing both checks
implies graph existence. The two
unconditional equivalences and their cubic bounds are outside this result.

## §3.3 · Lemma 3.5 and Propositions 3.6–3.7

[Violating prefixes](violating-prefixes.md) selects the earliest bad read in
an observable trace. [Path.first_violation](../../RAFormalization/WraPrefixes.lean) proves
Lemma 3.5 by cutting the actual machine run there. With the read-source
premise of §3.3, `Machine.violating_run` proves Proposition 3.6 for a
differentiated run ending at that read. The detection proof uses two
nonempty paths as in Definition 4.
The direct-edge version of Proposition 3.7 is sufficient for this pattern.
Lean does not prove that every violation has the direct-edge form.

## §3.4 · Algorithm 2 and Figure 11

[Backward analysis](backward-analysis.md) explains how a read seeds a visible
tuple, how Rule 4 crosses an intervening write, and how Rule 7 detects a
source write. [Saturation](saturation.md) identifies the least rule closure
with the tuples reached by successive rounds.

## §3.5 · Proposition 3.9 and Lemmas 3.10–3.12

- **Lemma 3.10** gives the visible invariant. `Interpretation.scanRun_visible`
  extracts the selected path from a scan, allowing the target itself at the seed.
- **Lemma 3.11** gives the hidden invariant. `Interpretation.scanRun_hidden`
  exhibits the intermediate write and the path from it to the read.
- **Lemma 3.12** connects a report to a violating run.
  `rejecting_scan_violates` proves the witness direction.
  [Detection completeness](completeness.md) explains `unsafe_of_witness`
  in the other direction.

The converse arguments for the tuple lemmas are combined along a single
violating path. The conclusion is machine-wide, without a separate biconditional
for each possible tuple or state. Combining the hidden-read theorem with register-origin tracking gives
`modelsWRA_iff_run_checks`.

[WraCorrectness.lean](../../RAFormalization/WraCorrectness.lean) packages
the result at one fixed point in `correct_at_saturation`.
`correct_after_preprocessing` supplies the graph premise from the two
rule checks for machines with distinct copy operands.

### Appendix B · Register positions in the proof of completeness

Lean neither proves nor uses Corollary B.4. In
[`Timeline.ready_of_rf`](../../RAFormalization/WraTimeline.lean), two
different write positions force different registers at the same cut.
When both positions refer to the same write, Rule 6 permits a hidden
tuple with equal registers. The register case of Rule 7 uses precisely
this form at the source write.

## §3.6 · Proposition 3.13 and Theorem 3.1

The fixed-point proof concerns termination and correctness. It supplies no
operation count for Proposition 3.13 or polynomial time bound for Theorem 3.1.
