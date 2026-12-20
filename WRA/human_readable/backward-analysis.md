# Backward analysis

## Seed and propagation

[Algorithm2.lean](../../RAFormalization/Algorithm2.lean) represents the
two sets in Figure 11 as `Fact M q status a cursor x`. The first
register `a` tracks the value of the target read. The cursor is a
thread or a register. Rule 1 seeds a visible tuple at a read, with the
reading thread as its cursor. Each `Scan` step moves a tuple from the
successor of one control edge to its predecessor.

`fact_iff_scanRun` in
[WraDerivation.lean](../../RAFormalization/WraDerivation.lean) exposes the
suffix selected by that derivation. `ScanRun.target` proves that its
last operation is a read on `x` that takes its value from register `a`
at the beginning of the suffix. At each step,
`Scan.target_predecessor` states where the first register's value came
from. Rule 9 follows the copy source in each tracked register position
that names the destination.

## Visible tuples

[WraGraphInvariant.lean](../../RAFormalization/WraGraphInvariant.lean) indexes the
store and graph by transition position. At a cut, `Reaches` says that
a cursor selects an event at or after the cut. For a thread cursor that
event runs on the thread. For a register cursor that event reads from
the write whose position is stored in the register. The selected event
is the target read or it happens before that read.

The proof of `scanRun_visible` inducts from the seed. The seed can
select the target read itself. In Rule 2 the new read precedes the
later thread event by program order, so its register becomes the
cursor. In Rule 3 the write supplies the read selected by the register
cursor, and the reads-from edge extends the path. Transparency preserves
the selected event. A copy substitutes the register that carries the
same source position before the edge.

## Hidden tuples and reports

Rule 4 crosses a write on the target variable and records it as the
intermediate write. The cursor at that write either names its thread
or names the register that carries the write's value to a later read.
In the first case the proof extends the path by program order. In
the second it extends by reads-from. Rule 5 changes from a thread
cursor to the distinct register read and preserves status. Rule 6
makes that move to the target register itself on a hidden path.

`scanRun_hidden` applies `scanRun_sound` at a hidden tuple. It obtains
the target read, its source, and an intermediate write on the same
variable. The cursor reaches the intermediate write, which strictly
happens before the target read.

## Failure soundness

Rule 7 tests a write of `x` to `a` against a hidden tuple for `x` and
`a`. Its cursor must be the writing thread or register `a`.
`rejecting_scan_violates` uses the hidden invariant to reach the
intermediate write from this source write. The thread case starts
with a program-order edge. The register case starts with a
reads-from edge to the cursor's selected read. The target invariant
supplies the edge from the same source write to the final read.

`realizesTaggedRuns` constructs the transition-indexed graph from
a tagged replay. Through a copy, the store carries the source
position with no new observable event. The projection to observable
event indices preserves program order and reads-from. Thus the
witness obtained at a Rule 7 failure is a witness in the run's
execution graph. [WraReplayGraph.lean](../../RAFormalization/WraReplayGraph.lean)
