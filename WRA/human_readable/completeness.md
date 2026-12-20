# Detection completeness

Start from writes `w` and `m` on `x` and a read `r` with
`w →hb m →hb r` and `w →rf r`. Choose the last write on `x` along
the happens-before path to `r`. Between that write and the read,
the interior of the path contains no write on `x`.
[`Graph.wraWitness_lastWrite`](../../RAFormalization/WraWitnessPath.lean)

## The visible portion

The last edge into `r` is program order. An edge from reads-from
would start at `w`, whereas the path from the intermediate write only
visits later events. Seed the visible tuple at `r`. Across a gap in
program order, keep the thread cursor and rewind the target register.
Across a reads-from edge, switch to a register cursor at the read,
follow copies backward, then switch to the writing thread when the
scan reaches the source of that read.

## The hidden portion

Cross the intermediate write with Rule 4. Continue along the earlier
happens-before segment while keeping the status hidden. A read on
`x` uses Rule 5 for a distinct register or Rule 6 for the target
register. A copy substitutes the source in the target register and
in a register cursor. The invariant in `Timeline.Ready` carries the
tuple appropriate to each of these cases.
[WraTimeline.lean](../../RAFormalization/WraTimeline.lean)

At `w`, the first register must be its destination. Rule 7 now fires.
`concrete_timeline` supplies the stores and transitions that the scan
needs, and `unsafe_of_witness` carries this proof back to the original
observable execution graph.
[WraConcreteTimeline.lean](../../RAFormalization/WraConcreteTimeline.lean)
