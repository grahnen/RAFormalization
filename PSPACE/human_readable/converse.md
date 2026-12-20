# From a cycle to an accepted word

## Classify the prefix

In [Provenance.lean](../../RAFormalization/PSPACE/Provenance.lean),
`classify_run` follows the control path, including paths that stop in
the middle of a block. Before output, all observable operations are writes.
Each output block contains just one transition. Once reads occur, the
layout of events in the observed prefix is fixed.

| Event | Zero-based position | Value written or read |
| --- | --- | --- |
| First write of i | 2i | Into the predecessor's start register |
| Second write of i | 2i + 1 | Into i's final register |
| Nil write | 2n | Into the nil register |
| Output of i, if present | 2n + 1 + i | From i's final register |

For a register of DFA i in state q, `Origin` gives four possibilities.
Its value is the initial value, the local second write, the nil write,
or the first write of the next thread. In the last case q must be the
state reached on the letters processed so far. During a round that word
depends on whether i has already advanced. At output it is the same word
for all threads. A read leaves all registers unchanged.

## Identify the source

In [Converse.lean](../../RAFormalization/PSPACE/Converse.lean),
`source_cases` uses both assumptions on the graph. A valid reads-from
edge supplies an ordinary matching write. Freshness rules out the initial
value and makes the remaining source unique. A successor source therefore
implies that the normalized DFA accepts the word.

## Order the events if a DFA rejects

Suppose thread p's DFA rejects. Put the threads in cyclic order beginning
just after p and ending with p. Within a thread put the first write before
the second. Put the nil write after all pairs and all outputs after nil.
The function `rank` implements this ordering, allowing gaps between numbers.

Program order and reads-from strictly increase rank. For a coherence edge
from b to a, take the read r of a that caused the edge in Figure 6.
There is a nonempty path from b to r. Inspect its last edge.

- If that edge is reads-from, it starts at a by uniqueness. Since b and a
  differ, the preceding part of the path strictly increases rank.
- If it is program order, it starts at one of the two writes of r's thread.
  The source a can be the local second write, nil, or the first write of the
  next thread. A successor source is impossible at p. Everywhere else the
  next thread ranks higher. The last predecessor thus either equals a or
  ranks below a.

In both cases b ranks strictly below a. `rank_co` formalizes this argument.
The proof also covers a prefix with only some outputs and the one-thread
case. A cycle would strictly increase rank back to its starting point.
Consequently no DFA rejects, and `normalized_intersection` recovers a word
over the original alphabet.

## Pass to all runs

[Correctness.lean](../../RAFormalization/PSPACE/Correctness.lean) keeps
the existence of graphs separate from the absence of cycles. For the
sufficiency direction, tag one arbitrary path. Graph existence transfers
to that domain by finite encoding. Any cycle on the tagged graph would
give a common word. Erase the tags to obtain a consistent graph for the
original run. For necessity, machine consistency supplies a graph for each
run, and a common word would give the cycle constructed in Figure 14.
