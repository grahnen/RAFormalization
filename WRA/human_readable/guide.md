# Reading the WRA proof

The [overview](overview.md) gives the paper order. For a first reading,
start with the statement of `correct_at_saturation` in
[WraCorrectness.lean](../../RAFormalization/WraCorrectness.lean).
Read the part before `:= by` as the contract. Lean names three hypotheses
`fresh`, `wf` and `valid`. These mean that fresh data values exist, the
machine is finite and reachable, and each tagged initialized path admits
a graph. The same round n works for **all** keys and all report states.

## Read a single tuple

In [Algorithm2.lean](../../RAFormalization/Algorithm2.lean),
`Fact M q .visible a (.thread t) x` records a suffix beginning at q.
The eventual read is on x and takes the value currently held in a.
A thread cursor identifies a thread event on the path to that read.
A register cursor selects a read that will use the value currently in
the cursor register. A hidden tuple additionally identifies an intervening
write on x. The target register and a register cursor can coincide.

`Scan op x after before` lists the **later** tuple first. In the Lean
constructor `Fact.step`, read the control edge forward and the tuple
derivation backward. In `ScanRun`, the operation list is in execution order.

## Follow Example 3.8 and Figure 12

Work upward from the last row of the run in the paper. The table below
lists the events in the order in which the algorithm visits them.

| Crossed event | Figure 11 | Result at the preceding state |
| --- | --- | --- |
| e₅ reads x from a on ϕ | 1 | q₂ has visible(a, ϕ, x) |
| e₄ reads y from c on ϕ | 2 | q₁ has visible(a, c, x) |
| e₃ writes y to c on θ | 3 | q₁ has visible(a, θ, x) |
| e₂ writes x to b on θ | 4 | q₁ has hidden(a, θ, x) |
| e₁ writes x to a on θ | 7 | Report q₁ |

The target stays a. The cursor changes from ϕ to c to θ, recording
the reads-from edge from e₃ to e₄. The path after e₂ is
e₂ →po e₃ →rf e₄ →po e₅. The read e₅ takes its value from e₁.
This supplies the two paths and the source edge in Definition 4.

## Follow the two implications

**Report implies violation.** Start at `FailureAt`. Use `fact_iff_scanRun`
in [WraDerivation.lean](../../RAFormalization/WraDerivation.lean) to
choose one suffix. Read `Interpretation.Means` and `scanRun_sound` in
[WraGraphInvariant.lean](../../RAFormalization/WraGraphInvariant.lean).
`rejecting_scan_violates` attaches the source write. Follow
`realizesTaggedRuns` in [WraReplayGraph.lean](../../RAFormalization/WraReplayGraph.lean)
to see how positions in the operation list correspond to observable events.
This proves the forward implication of `modelsWRA_iff_no_report` by contradiction.

**Violation implies report.** Read [the prefix argument](violating-prefixes.md)
and [the backward traversal](completeness.md). In
[WraTimeline.lean](../../RAFormalization/WraTimeline.lean), read `complete`
first. It chooses the last relevant write, seeds a scan, moves to the
middle, then reaches the source. Read the helper lemmas only when a step
needs explanation. `concrete_timeline` supplies the control path and
register history from an actual run. `unsafe_of_witness` gives the report.
The `valid` hypothesis ensures that a violating run can be examined this way.

## Match Appendix B to the induction

| Paper | Lean entry | What to follow |
| --- | --- | --- |
| B.1–B.2 | `ScanRun.target`, `Timeline.written_register` | The register carrying the final read's source |
| B.3 | `Scan.copyThread`, `Scan.copyRegister` | Substitute the source in every slot naming the destination |
| B.4 | No Lean counterpart. See `Timeline.ready_of_rf` | Prove distinctness locally when two different write positions must be tracked |
| B.5 | `ScanRun.cursor` | Locate a future read on the suffix selected by this derivation |
| B.6–B.9 | `Timeline.thread_gap`, `register_gap`, `Ready` | Rewinding to the preceding selected event |
| B.10 | `Scan.intermediate` | Crossing the write on x |
| B.11–B.12 | `Timeline.complete` | Preserving hidden status until Rule 7 |

These are correspondences of proof steps. The [overview](overview.md)
states which implications Lean proves separately.

## Check the proof

From the repository root run `lake build RAFormalization.WraCorrectness`.
In a Lean file, the following commands display the main statements and
the assumptions used by the kernel.

```lean
import RAFormalization.WraCorrectness
#check RA.Machine.modelsWRA_iff_three_conditions
#check RA.Path.first_violation
#check RA.Machine.violating_run
#check RA.Algorithm2.correct_after_preprocessing
#check RA.Algorithm2.modelsWRA_iff_run_checks
#print axioms RA.Algorithm2.correct_at_saturation
```
