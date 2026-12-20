# Runs and execution graphs

## Machine and trace

[Machine.lean](../../RAFormalization/Machine.lean) encodes the three
operations of §2.1 as `Op.write`, `Op.read`, and `Op.copy`. A `Path`
witnesses the sequence of control edges. A step carries a payload which
`execute` uses on writes. A read returns the current contents of its
register. A copy changes the destination to the contents of the source.

[Trace.lean](../../RAFormalization/Trace.lean) replays the path with
`events`. Writes and reads emit one event each. Copies change the store
and emit no event. List indices distinguish occurrences, even when two
events have identical labels. `programOrder` relates earlier events to
later events on the same thread. `ReadsFrom` requires exactly one earlier
source per read, with the same variable and value. The analysis in §3
takes sources from the run's ordinary writes.

## Figures 6 and 7

[Execution.lean](../../RAFormalization/Execution.lean) gives each variable
a threadless initial write. The numbered observations carry all edges.
For fixed reads-from choices, `Execution.build` starts with three empty
relations. At position r, add the incoming program-order and reads-from
edges. Add b →pco a for distinct earlier writes on the same variable if
a supplies r and b reaches r in the updated graph.

`Execution.build_eq_traceGraph` proves equality with the graph used in
[Semantics.lean](../../RAFormalization/Semantics.lean). The induction
keeps exactly the edges of the prefix and separates coherence witnesses
at its last event from those at earlier events. On a write the new
reads-from set is empty. Silent copies do not advance the event index.

## Differentiation

Section 2.2 distinguishes writes of the same variable by value. For
Lemma 2.3, `tag` pairs each write payload with its position. Initial
registers use tag zero, and actual writes have positive, distinct tags.
`Path.tag` preserves the control edges because payloads do not control
the transitions. `tagged_rf_unique` uses distinct tags to identify the
sole eligible source of each read whenever a graph exists.

`tagged_consistent_forget` projects away the tags. Each matching
tagged write and read still match after the projection, so the chosen
reads-from relation remains legal. The event kinds, variables, and
threads are unchanged by this projection, which lets the proof use the
same graph. A finite run uses finitely many payloads, so this construction
can be encoded into any data domain with fresh values outside every
finite list.

[The fixed-domain proof](../../RAFormalization/Differentiation.lean)
encodes just the observed values, applies the hypothesis on differentiated
runs in the given domain, decodes the resulting consistent trace and
then forgets the tags. The same proof works for all three models.
