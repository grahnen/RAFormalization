# Saturation

[WraSaturation.lean](../../RAFormalization/WraSaturation.lean) starts
`Round M 0` with the read seeds. Round `n + 1` retains every tuple
from round `n` and adds the predecessors given by one application of
a propagation rule. The key consists of the state, variable, and
tuple. Rule 7 checks for a report using the tuples at that round.

`eventually_iff_holds` proves the fixed-point characterization in
both directions. Induction on the round turns each entry into a rule
derivation. Induction on the length of the selected suffix places a
rule derivation in some round. In the step case the suffix loses its
first operation and its tuple is available one round earlier.

`finite_saturation` takes a list covering all derivable keys. For each
derivable key in the list, it takes a round when the key is present.
The maximum of those rounds contains them all because the rounds
are monotone. `finite_reports` applies this bound to the two cursor
cases in Rule 7. At that bound a state is reported exactly when it
has a Rule 7 derivation.

## Obtaining the enumeration from the machine

[WraCorrectness.lean](../../RAFormalization/WraCorrectness.lean) proves
`fact_support` by induction on a Figure 11 derivation. The state is a
transition source, the variable occurs on a read, and a thread cursor
comes from a read or a write. The remaining coordinates range over the
machine's registers and the two statuses. Enumerating this product covers
every derivable key even if the ambient type of state names is infinite.
`saturation_of_wellFormed` takes the maximum round over this list.
`correct_at_saturation` applies Rule 7 to that single round.
