# The register machine

## DFA intersection

[DFA.lean](../../RAFormalization/PSPACE/DFA.lean) represents a DFA by
a finite state set, an initial state, a transition function, and an
accepting predicate. The automata share one alphabet. `none` is the
fresh termination symbol `#`, and `some a` is an ordinary letter.
On `#` the automaton goes to a new final state if its old state accepts,
and to a sink otherwise. Both new states go to the sink on further
input. `normalized_intersection` proves that common accepted words are
precisely the old common words followed by the termination symbol.

## Initialization

[DFAReduction.lean](../../RAFormalization/PSPACE/DFAReduction.lean)
constructs a single-variable machine. Each DFA has its own thread and
one register per normalized state. The distinguished nil thread has
one register and one write.

Thread `i` first writes into the start-state register of its predecessor
and then writes into its own final-state register. The predecessor
index wraps cyclically. The nil write follows these pairs. The
machine then reaches `q_main` over an epsilon edge.

[Initialization.lean](../../RAFormalization/PSPACE/Initialization.lean)
inducts on the number of completed pairs. `initPrefix_step` identifies
the two registers updated by the next pair. `execute_initialization`
builds the whole path and records the two writes per thread and the
nil write. It uses distinct positive natural-number payloads.
`initialized_token` shows that the first-write value of thread
`next i` appears in exactly the start-state register of DFA `i` among
that DFA's registers.

## Shifting and output

From `q_main`, the machine chooses a symbol and enters the first DFA's
selection state. For DFA `i`, it chooses a state `q` and copies the
value of its register into the register for the successor of `q` on
the selected symbol. It copies nil into every other register of
that DFA. After the last DFA it returns to `q_main`. An epsilon edge
out of `q_main` starts the output sequence, which reads each final-state
register on its own thread.

[Paths.lean](../../RAFormalization/PSPACE/Paths.lean) expands each fixed
sequence of operations into individual transitions using a state for
each interior position. Epsilon edges use a self-copy as in Remark 2.2.

`dfarm_wellFormed` in [Finite.lean](../../RAFormalization/PSPACE/Finite.lean)
enumerates the registers and blocks for a finite input alphabet. It
then constructs a path to each kind of block entry, so the resulting
transition endpoints satisfy the reachability condition of §2.1.
