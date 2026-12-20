# Violating prefixes

`Graph.hb` in [Graph.lean](../../RAFormalization/Graph.lean) is the
transitive closure of program order and reads-from. In an execution
graph, each generating edge goes forward in the trace.
`Reach.forward` extends this order to every nonempty path. In
particular, the source write occurs before the intermediate write, and
the intermediate write occurs before the read.

`Graph.badPrefix_iff` says that a witness through read `r` remains a
witness on any prefix containing `r`. The two happens-before paths and
the reads-from edge stay in the prefix because their edges go forward.
`Graph.firstBadRead` uses induction on the prefix length. If the
preceding prefix already has a witness, the induction hypothesis
selects its earliest one. Otherwise, a witness in the current prefix
must end at the event just added.

`firstWraViolation` instantiates this argument on the observable trace.
`traceWRA_iff_no_witness` in
[WraSpec.lean](../../RAFormalization/WraSpec.lean) then uses uniqueness
of the reads-from relation to pass between the existence of a
consistent graph and absence of an ordered witness.

## Cutting the machine run

[WraPrefixes.lean](../../RAFormalization/WraPrefixes.lean) proves
`Path.first_violation` for Lemma 3.5. Locate event r by descending through
the operations. A copy consumes one operation and zero event positions.
A read or write consumes one of each. Stop immediately after the selected
read. Split the control path there and restrict reads-from to the first
r + 1 events. Every retained read keeps its unique source because sources
occur earlier. Both paths to r also stay inside the cut.

For Proposition 3.6, assume that every read has an earlier matching write.
`Machine.violating_run` uses Lemma 2.3 to consider a differentiated run.
Build its reads-from graph using the earlier writes. If every such graph
were consistent the machine would satisfy WRA. Cut a violating graph at
its first bad read. Differentiation survives the cut and the read's
source supplies the required matching write.
