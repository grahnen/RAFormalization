# Which WRA rule changes are necessary?

**Figure 11 can keep two statuses.** Delete the different-register branch of
Rule 6 and make Rule 5 preserve its incoming status. Rule 4 already switches
to `hidden` when the scan reaches a suitable write. This removes the reason
for `link` and the special copy cases in [the earlier proposal](WRA-rule-changes.md).

This conclusion assumes that Rules 8 and 8′ preserve every unaffected tuple,
Rule 9 substitutes register fields only, and self-copies act as identities.
The printed inequalities conflict with some of these cases. Figures 9 and 10
also have an independent copy problem.

I compared Figures 9–11 in the SI TCS paper with the [rule changes](WRA-rule-changes.md),
[correctness argument](WRA-correctness.md) and the Lean rules at `eaacd60`.
The [current Lean proof](WRA-correctness.md) implements the two-status
repair below. Implementation observations below concern
the behavior described in the notes. I did not inspect the Rust code.

## Why the two changes are independent

Each line is a linear machine with all prefixes allowed. All operations use
variable x. `WA(a)` is a write by A to register a and `RB(b)` a read by B
from b. Use fresh write values to identify sources. In the safe examples
the same source choices work even with repeated values.

**1. Rule 6 can invent a path without any copies.**

```
WB(b)   WA(a)   RB(b)   WB(b)   RB(a)
```

Rules 1 and 4 give `hidden(a,B)` immediately after the first read.
The second branch of Rule 6 gives `hidden(a,a)` before that read, so Rule 7
flags A's write. But B read its own first write. A's write reaches only
the last read, with no path to B's intervening write.

**2. Deleting all of Rule 6 still leaves this false alarm.**

```
WA(b)   WA(a)   b := a   RB(b)   RB(a)
```

Both reads get A's second write, and there is no later write. Rules 1, 5
and 9 give `visible(a,B) → hidden(a,b) → hidden(a,a)`. Rule 7 flags the
second write. The first write initializes b so even the printed ghost check
passes. The shorter example in the earlier notes assumes corrected preprocessing.

**3. Rejecting every new register equality loses a real violation.**

```
WA(b)   WA(a)   b := a   RB(b)   WB(b)   RB(a)
```

The added write is between the two reads on B. A's second write reaches
it via the first read, and it reaches the final read by program order.
The copy must preserve the connection in this example. All three machines
pass both printed preprocessing checks.

## A two-status repair for Figure 11

For a read on x by θ from b, write the transfer backward from the fact
after the read to the fact before it. Keep the first register a fixed.

| Rule | After the read | Before the read | Condition |
| --- | --- | --- | --- |
| 5 | `visible(a,θ,x)` | `visible(a,b,x)` | a ≠ b |
| 5 | `hidden(a,θ,x)` | `hidden(a,b,x)` | a ≠ b |
| 6 | `hidden(a,θ,x)` | `hidden(a,a,x)` | a = b |

Only the first row changes Rule 5. The third row is the retained branch of
Rule 6. Equivalently, extend Rule 2 to the same variable for distinct
registers and remove Rule 5. Keep Rules 3, 4 and 7 as printed.

In example 2, substitution now produces `visible(a,a)`. It cannot trigger
Rule 7, and neither write rule can turn it into a thread fact because
they require distinct registers. In example 3, Rule 4 has already seen
B's write. The same substitution gives `hidden(a,a)`, which can close
the violation. Without copies, two distinct register positions never
merge. In that setting, deleting Rule 6's second branch suffices under
the stated transparency assumptions. A pending same-variable read with
distinct registers can only be resolved at its source by Rule 4, which
accepts either status. Preprocessing rules out resolving it at a write
to a different variable.

### Why it works for arbitrary machines

Assume reachable control states and successful semantic preprocessing.
Each read has an earlier source write on its variable, identified by
register provenance. Take globally fresh write identifiers. With an
unbounded domain these are legal values, and a safe choice of sources
survives projection to arbitrary payloads. Use Definition 4's happens-before paths. A bad
pattern has distinct writes w and m on x and a read r with
`w →hb m →hb r` and `w →rf r`.

**Soundness.** Follow one derivation backward from a seed read r. The
target register always carries the value returned at r. A thread cursor
selects a later event of that thread, initially r itself. A register
cursor selects a later read that gets the register's current value.
The selected event reaches r, allowing equality. In the hidden case the
path includes a write m on x strictly before r, possibly at the selected
event. For a register cursor that event is a read, so it strictly precedes m.

Rules 2, 5 and 6 prepend a read by program order and preserve the status.
Rules 3 and 4 prepend the source write by reads-from or, for Rule 4's
thread case, by program order. Rule 4 establishes a write on x without
overwriting the target. Transparency and substitution preserve the two
tracked values. Rule 7 supplies w and connects it to the selected event
by program order or reads-from. The latter case requires the two register
positions to coincide. Thus the derived path really passes through m.

**Completeness.** Expand a violating path through m into program-order
and reads-from edges. Scan it backward from r. Its last edge is program
order because the only reads-from edge into r starts at w. Keep the thread
cursor across program-order steps. For a reads-from step, record the
downstream read's actual register and trace it through copies to the
source. Rules 3 and 4 resume at the writer's thread. At m, Rule 4 makes
the status hidden, whether the outgoing edge is program order or reads-from.
When a selected reads-from edge starts at w, the scan has already
crossed m. If its read uses the target register, Rule 6 applies. If different registers
hold w's value, they coincide when traced back to its write. Rule 7 then
closes on the register or the thread. Skipped operations preserve the
tracked values by construction. Each rule needs only one successor fact,
so a finite derivation follows a single control path even with branching
and loops.

This argument addresses the verdict. In particular, a visible register
fact can now wait for a read on x. The earlier proof's assertion that
such a read is always on a different variable does not transfer.

## Audit of the earlier changes

### Figures 9 and 10

| Item | Assessment |
| --- | --- |
| Figure 9, Rule 2 | Necessary register test, already printed correctly. A lone read from an untouched register suffices. Early exit is optional if the final verdict retains the failure. |
| Figure 9, Rule 5 | Allowing the same register is correct but redundant. Rule 1 seeds that exact fact at the same state. This reasoning does **not** extend to Figure 10, where the tracked variable may differ. |
| Rules 3 and 4 | Retain the source mapping in Rule 4. Rule 3 is redundant once Rule 7 covers all non-destinations. A version preserving the destination instead of the source is unsound and must be removed or corrected. |
| Rule 7 | For `a := b`, preserving c requires `c ≠ a`. If different letters implicitly mean different registers, this condition is already present. The captions explicitly specify only `b ≠ a`. |
| Self-copies | Remark 2.2 allows them. Apply identity transfer or eliminate them before checking. |

One transfer suffices for all copies. Replace each tracked occurrence of
the destination by the source. Leave other registers and the tracked
variable unchanged. See [the concrete false alarms](PAPER-ERRORS.md#figures-9-and-10-rule-7-makes-propositions-33-and-34-false).

### Figure 11

| Item | Assessment |
| --- | --- |
| Rule 6, same register | Needed with Rule 5 restricted to distinct registers. Removing it misses `WA(a) RB(a) WB(b) RB(a)`. |
| Rule 5, distinct registers | Needed or covered by an expanded Rule 2. Deleting it misses `WA(a) WA(b) RB(b) RB(a)`. |
| New link and Rule 7 extension | Needed within the earlier design if regular merges are discarded. Example 3 fails without the link or its closing case. Both disappear in the two-status repair. |
| Rule 4 on links | Redundant even in the earlier design while Rule 5 also emits an ordinary hidden fact. See below. |
| Rules 8 and 8′ | Both overwrite checks are essential. Preserve equal-register facts across reads and unrelated writes. This agrees with the transparency prose and requires exempting these rules from the global inequality. |
| Rule 9 | Substitute only in register positions. Preserve already equal positions. The earlier design must block new equality for speculative hidden facts. Visible merges are harmless. The two-status repair needs no filter. |

**Why Rule 4 on links is redundant.** The earlier design emits both
`hidden(a,b)` and `link(a,b)` from a hidden thread fact. They survive
the same transparent steps until a copy merges their positions. Before
that point the ordinary fact can perform exactly the same Rule 4 step.
Afterward the registers remain equal, so Rule 4 cannot apply to the link.
Alternatively, keep Rule 4 on links and omit the ordinary Rule 5 output
for hidden input. The link can resolve the write on x, and preprocessing
excludes a different-variable source. Removing **both**
routes misses `WA(a) WA(b) RB(b) WB(b) RC(b) RC(a)`.

**Why transparency matters.** Each row drops just the stated requirement
from the two-status version.

| Dropped requirement | Trace | Error |
| --- | --- | --- |
| Stop at a write to the target | `WA(a) WA(b) WA(a) RA(a)` | False alarm at the first write |
| Stop at a write to the cursor register | `WA(a) WA(b) WB(b) RB(b) RB(a)` | False alarm using the overwritten b |
| Keep equal positions across reads | `WA(a) RA(a) RB(a) WB(b) RB(a)` | Miss at A's write |
| Keep equal positions across unrelated writes | `WA(a) WA(b) RB(a) WB(b) RB(a)` | Miss at A's first write |

## Reproducing the checks

Run `python3 check_wra_rules.py` in this repository. The [checker](check_wra_rules.py)
compares two finite systems. One tracks reachability from each still-stored
write to thread and register endpoints, plus whether that path has passed
a later write on the same variable. The other scans Figure 11 derivations
forward from possible Rule 7 writes to Rule 1 reads. It explores every
reachable pair until both systems report a violation or one disagrees.
Ghost and mismatched reads are excluded from this comparison.

For **three registers, two threads and two variables**, including self-copies,
the two-status repair and the earlier proposal each agreed with the graph
test on 15,633 state pairs and 420,381 transitions. Removing the earlier
link case of Rule 4 also passed. Without copies, fixing only Rule 6 under
the stated assumptions passed on 13,003 pairs and 232,632 transitions.
There is no trace-length cutoff. The finite alphabet limits these checks.
The removal tests use two registers, three threads and two variables.
Lean now verifies the general verdict in `Algorithm2.modelsWRA_iff_pipeline`.
