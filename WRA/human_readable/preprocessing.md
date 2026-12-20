# Preprocessing

## Proposition 3.2, clauses 1 and 2

In [WraConditions.lean](../../RAFormalization/WraConditions.lean),
`GhostRead` means that a read is preceded by no write or copy to its
register. `PriorWrite` compares the register just before the read with
the earlier write events on its variable. Since reads preserve the store,
this is exactly the value returned. The earlier write can target any register.

For necessity, append the read to its prefix. A graph for this run supplies
the required earlier write. If the register was never assigned, its own
initial contents survive. On a tagged replay this gives tag zero, whereas
every write has a positive tag. For sufficiency, `PriorWrite.graph` inducts
along the path. At each read it extends the supported prefix with the
matching write. Choose one source for each read. On differentiated runs
`ReadsFrom.unique` makes the choice unique, so clause 3 gives consistency.
Lemma 2.3 carries it to every run.

## §3.2.1 · Figure 9

The predicate `GhostTuple M q a` in
[WraPreprocessingRules.lean](../../RAFormalization/WraPreprocessingRules.lean)
means that register a belongs to regs(q). Rule 1 inserts the register read.
Rule 2 checks the initial state. Rules 3 and 4 both propagate the source of
a copy, starting from membership of its source and destination respectively.
Rules 5 and 6 carry a fact across a read and across a write to another
register. With distinct copy operands Rule 7 propagates the tracked register.

## §3.2.2 · Figure 10

`MismatchTuple M q a x` keeps the variable of the eventual read.
Rule 2 tests the successor of a write into a on a different variable.
`MismatchTuple.toGhost` drops the variable. `GhostTuple.withVariable`
recovers one by induction, starting with the read that seeded the tuple.

## From register contents to graphs

[WraOrigins.lean](../../RAFormalization/WraOrigins.lean) traces the value
of a register through a suffix. A read leaves it unchanged, a write to it
stops the search, and a copy to it redirects the search to the source.
`live_iff` relates this calculation to a path ending in a read.
`ReadsInitialOrigin` includes values that crossed copies.
`MismatchUnsafe` locates the supplying write and compares its variable
with the read variable.

[WraPreprocessing.lean](../../RAFormalization/WraPreprocessing.lean)
proves `validGraphs_iff_matchingOrigins`. In one direction, maintain that
every live register for x contains a value of an earlier write on x.
At the initial cut no register can be live. When a write supplies a live
register, the matching-origin hypothesis gives the variable equality.
At a read this invariant provides a legal source.

Conversely, replay with fresh positive tags and initial tag zero.
A read of the initial contents has no matching write. A read derived
from a write on a different variable has no matching write on its own
variable with that tag.

Finally, `MismatchTuple.of_live` proves that for distinct copy operands
each live dependency derives a Figure 10 fact. Use Rule 4 for a destination
and Rule 7 otherwise. Erasing the variable yields the corresponding
Figure 9 fact. Hence `validGraphs_of_no_preprocessing_failure` supplies
the graph premise of Proposition 3.9 under that restriction.

The two detection implications are also available separately.
`GhostRead.detected` starts with a read of an unassigned register.
`MismatchUnsafe.detected` starts with a supplying write on the other
variable. Both use the distinct-copy-operands hypothesis.
