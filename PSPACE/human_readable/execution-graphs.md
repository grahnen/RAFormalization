# Output events and execution graphs

[Output.lean](../../RAFormalization/PSPACE/Output.lean) proves by
induction that the output prefix of length `k` emits exactly one
read on each of the first `k` threads and leaves the store unchanged.
At position `i` in that prefix, the read value is the contents of
the final register of DFA `i`.

`commonWord_has_output_run` concatenates the initialization, shifting,
and output paths. The shifting steps are silent. Its observable
trace consists of two writes per thread, the nil write, and the reads.
The value of read `i` is the first-write value of thread `next i`.
`successor_readsFrom` places the reads-from edges by occurrence index.
The source is in the initialization prefix, and the read is in the
output suffix. The variable and value match. The composed theorem
`commonWord_has_output_graph` gives the initialized path and this
reads-from relation together.

## The coherence cycle

Figure 6 adds each read's program-order and reads-from edges before
testing whether a write happens before that read. In a forward trace,
a path to the read lies entirely in the prefix ending at the read.
`traceGraph_co_iff` uses this observation to give the coherence test
directly in terms of happens-before in the trace graph.
[Coherence.lean](../../RAFormalization/PSPACE/Coherence.lean)

The chosen payloads distinguish all the writes. This determines
reads-from in every valid graph for the output trace. Write `u_i` for
the first write of thread `i` and `v_i` for its second. Read `r_i`
takes its value from `u_{i+1}`. Program order gives
`v_i →po r_i`, so Figure 6 gives `v_i →pco u_{i+1}`. Each pair
`u_i →po v_i` supplies the other edge used to go around the cycle.

`successor_output_cycle` concatenates these pairs from thread zero
through the last thread and closes the path when the thread index
wraps to zero. `commonWord_violates_RA` applies the cycle to the run
built from the common word. The machine has one variable, so the same
cycle violates SRA by `commonWord_violates_SRA`.
[Cycle.lean](../../RAFormalization/PSPACE/Cycle.lean)
