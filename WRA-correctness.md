# Correctness of the two-status WRA rules

[The main theorem](RAFormalization/WraPreprocessing.lean),
`RA.Algorithm2.modelsWRA_iff_pipeline`, states that for any machine M,
initial value zero and unbounded data domain,

```lean
M.ModelsWRA zero ↔ Preprocessed M ∧ ¬ ∃ n, ReportsIn M n
```

The left side quantifies over every initialized run. A run needs a
reads-from choice satisfying Definition 4. Initial writes are excluded
as sources. The right side checks ghost reads and mismatches, then
tests whether any round of Algorithm 2 reports a violation.

## The change to Figure 11

[Scan](RAFormalization/Algorithm2.lean) is the single transfer relation used
by the derivations and the saturation rounds. Given a read of x by θ from b,
the first register a holds the value of the final read.

| Rule | After the read | Before the read | Condition |
| --- | --- | --- | --- |
| 5 | `S(a,θ,x)` | `S(a,b,x)` | a ≠ b |
| 6 | `hidden(a,θ,x)` | `hidden(a,a,x)` | a = b |

Rule 5 preserves S. Rule 6 requires the same register. Only Rule 4 can
change visible to hidden. Rules 8 and 8′ follow the figure's transparency
prose. They preserve every unaffected tuple, including equal-register
tuples. Rule 9 substitutes the source for the destination in both register
positions and handles a self-copy as identity. No third status or test
for merged registers is needed.

A copy can make the two positions coincide. If the fact was visible,
Rule 7 cannot consume it. If it was hidden, the scan already has an
intermediate write and the equality connects the source to an earlier
read on the path to that write.

## Soundness

[WraDerivation](RAFormalization/WraDerivation.lean) shows that a derived
fact comes from a single control suffix. At every cut its first register
supplies the target read r. A thread cursor identifies a later event on
that thread. A register cursor identifies a later read from the current
contents of that register.

[WraGraphInvariant](RAFormalization/WraGraphInvariant.lean) proves that
the selected event reaches r, allowing equality. For a hidden fact it
reaches a write m on x, possibly the selected event itself, and m strictly
happens before r. Rule 4 establishes this stronger fact at a write.
Rules 2, 5 and 6 prepend a read and preserve the fact's status. Rule 3
follows a reads-from edge to its write. Copies and transparency preserve
the tracked values.

Rule 7 supplies w, the source of r. Its thread alternative uses program
order to enter the selected path. Its register alternative uses reads-from
to the selected earlier read. Either gives `w →hb m →hb r` and `w →rf r`.
[WraReplayGraph](RAFormalization/WraReplayGraph.lean) transfers the
argument from transition positions to observable event indices.

## Completeness

Choose the last write m on x in the interior of a violating path.
The last edge into r must be program order because the unique reads-from
edge starts at w. Seed the scan at r. Between r and m, follow program
order by keeping the thread, and follow reads-from by tracking the
read's register back to its writer. If m supplies a read on this path,
Rule 5 keeps the visible fact until the scan actually crosses m.
Rule 4 then establishes hidden in either cursor case.

Before m, a read on x uses Rule 5 for distinct registers or Rule 6 for
the same register. Both preserve hidden. [WraScanCompleteness](RAFormalization/WraScanCompleteness.lean)
traces both registers through intervening operations, including copies
that merge them. At w, the register carrying its fresh value is the
write destination. Rule 7 now fires. [WraTimeline](RAFormalization/WraTimeline.lean)
and [WraConcreteTimeline](RAFormalization/WraConcreteTimeline.lean) prove
this for actual initialized runs.

## Assumptions and scope

- [WraPreprocessing](RAFormalization/WraPreprocessing.lean) proves that
  the guarded preprocessing passes succeed exactly when every tagged run
  has a valid reads-from graph. It also proves that any one unbounded
  domain suffices by encoding the finitely many values used in a run.
- The guarded passes use [Live](RAFormalization/Machine.lean), which follows
  the source on overwritten destinations and treats self-copies as
  identities. `correct_after_printed` separately proves the Algorithm 2
  verdict given successful literal Figures 9–10 and no self-copies.
  These printed passes can reject safe machines. See [the counterexamples](PAPER-ERRORS.md).
- [WraSaturation](RAFormalization/WraSaturation.lean) connects derivations
  to rounds and proves stabilization when the tuple space has a finite
  enumeration. Implementation correspondence and the runtime bound are open.
