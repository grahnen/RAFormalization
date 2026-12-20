# Earlier three-status WRA proposal

> This note records the earlier design at `eaacd60`. The current Lean proof
> uses [two statuses](WRA-correctness.md). See the [rule audit](WRA-rule-audit.md)
> for which changes remain necessary.

This note describes the changes to the ghost-read and variable-mismatch
preprocessing rules (Figures 9 and 10) and the WRA saturation rules (Figure 11).
Rule numbers refer to the SI TCS paper.

The WRA pass searches for two distinct writes `w` and `m` to the same
variable `x`, and a read `r` of `x` that takes its value from `w`. A
violation requires both `w →hb m` and `m →hb r`. In the backward search,
the first register in a tuple tracks the value eventually returned by
`r`. The second position names either a thread that can continue the
path or a register whose value feeds an earlier read on that path.

## Figure 9, Rule 2 — Match an initial register fact

Report `Unsafe` if any **register** is marked at the initial state. This
is how the rule is printed. The Rust matcher used a shared-variable slot
for the marked register, so it could miss a read directly from an
untouched register.

A marked register is one whose current value can reach a read. At the
initial state, such a value has no originating write under the paper's
no-initial-read convention. The checker now stops the pipeline at a
ghost-read failure, since the later checks assume the earlier checks
passed. [Counterexample](../ccchecker/graphs/simple/ghost_rule2_direct_read.rm)

## Figure 9, Rule 5 — Reads are transparent to all registers

Carry a marked register backward unchanged across any read. Remove the
implementation's restriction that the marked register differ from the
register being read. A read leaves the store intact, including the
register it reads. This restores the printed rule and makes the
transfer agree with the operational semantics.

## Figures 9 and 10, Rules 3 and 4 — Trace the copy source

For a copy `a := b`, a fact about `b` after the copy stays a fact about
`b` before it (Rule 3). A fact about `a` after the copy becomes a fact
about `b` before it (Rule 4). For the mismatch analysis, the variable
in the fact stays fixed. The copy moves a value between registers.
It does not change the variable of the read being tracked.

Figure 10 already prints Rule 3 with the source register on both sides.
The Rust version used the destination on both sides, which could trace
a read back to a value the copy had overwritten. Rule 4 already had the
intended source/destination mapping. [Counterexample](../ccchecker/graphs/simple/mismatch_copy_destination.rm)

## Figures 9 and 10, Rule 7 — Require `c != a` for copy transparency

For `a := b`, propagate a fact about `c` unchanged only if `c != a`.
Rule 4 takes care of `c = a`. There is no need to exclude the source
`b` from transparency, because the copy leaves that register intact.

The condition is missing from both printed Rule 7s. Without it,
`write x into a; b := a; read x from b` can falsely trace the read back
to the initial contents of `b`. Similarly, if `b` previously held a
value written to `y`, the mismatch analysis can falsely attribute the
read of `x` to that overwritten write. [Ghost-read counterexample](RAFormalization/Counterexample.lean) · [Mismatch counterexample](../ccchecker/graphs/simple/mismatch_copy_destination.rm)

## Figure 11, Rule 6 — Keep the same-register branch

From `hidden(a)(θ)(x)`, an earlier read of `x` by `θ` **from `a`**
produces `hidden(a)(a)(x)`. Delete the branch that draws the same
conclusion from a read from a different register `b`.

The earlier read needs to help connect `w` to the intermediate write
`m`. Reading directly from the tracked register supplies that
connection. A read from `b` supplies a connection from the value in
`b`, whose origin still has to be established. The printed branch
could report a violation even when `w` happens before only the final
read. The new link rule below handles the case in which `b` turns out
to hold the same source value. [Counterexample](../ccchecker/graphs/simple/figure11_rule6_counterexample.rm)

## Figure 11, Rule 5 and the new link rule — Distinguish the two obligations

Keep Rule 5's search for a distinct intermediate write. Given a
continuation on `θ` and an earlier read of `x` by `θ` from `b != a`,
Rule 5 records `hidden(a)(b)(x)` as a candidate that can use the source
of that earlier read as the intermediate write. The search still has
to find that source and establish that it differs from `w`.

When the continuation is already hidden in the thread form, it has
established an intermediate write. For the same read from `b != a`,
also produce `link(a)(b)(x)`. This fact asks whether the source of the
earlier read can connect `w` to the intermediate write already on the
path. The two conclusions are separate alternatives. If the earlier
read also takes its value from `w`, that rules out using its source as
an intermediate write and establishes the reads-from hop for the link.
[False positive without the distinction](../ccchecker/graphs/simple/figure11_copy_alias_paper_pipeline.rm) · [Missed violation if all aliases are dropped](../ccchecker/graphs/simple/figure11_alias_completeness.rm)

## Figure 11, Rule 4 — Resolve a link at its source write

Allow the register branch of Rule 4 to consume `link(a)(b)(x)`. When
scanning backward over a write of `x` into `b != a` by `θ`, produce
`hidden(a)(θ)(x)`. The write supplies the earlier read on the
established path. The search can now continue backward through the
writer's thread.

Rules 2 and 3 continue to follow reads-from hops on a different
variable. The added link rule is for reads on `x`, so its register
obligation is resolved by Rule 4 instead.

## Figure 11, Rule 7 — Let an established link close the violation

Keep the failure cases for `hidden(a)(θ)(x)` and `hidden(a)(a)(x)`
at a write of `x` by `θ` into `a`. Also report failure at that write
if `link(a)(a)(x)` holds after it.

In the link case the intermediate write is already established, and
the same register in both positions shows that the earlier read and
the final read take their values from this source write. A link with
two different registers still has an unresolved reads-from hop and
cannot by itself trigger failure.

## Figure 11, Rules 8 and 8′ — Preserve facts across operations that do not change them

Rule 8 carries a fact across a write only if the write overwrites
neither the tracked final register nor a register in the second
position. Apply this test to link facts as well.

Rule 8′ carries every fact across a read, including equal-register
facts such as `hidden(a)(a)(x)` and `link(a)(a)(x)`. Reads do not
change the store. Figure 11's transparency prose already says to
preserve any unaffected tuple. Clarify that its distinct-register
side condition does not exclude these cases. The old implementation
dropped the equal-register fact across an unrelated read, which
could erase a genuine violation. [Counterexample](../ccchecker/graphs/simple/figure11_audit_trans-read.rm)

## Figure 11, Rule 9 — Substitute typed register fields and handle aliasing by obligation

Across `a := b`, replace each occurrence of `a` in a **register field**
by `b`. Thread and variable fields retain their identities even if their
names coincide with a register name. The old Rust substitution operated
on the spelling of a name rather than its type and could accidentally
rename a thread. [Counterexample](../ccchecker/graphs/simple/figure11_audit_copy-names.rm)

If two previously distinct tracked registers become equal under the
substitution, apply the following cases:

- Drop a regular two-register obligation that still needs distinct
  origins. In the same-variable Rule 5 case, the two reads have been
  traced to one origin, so the second read's source cannot serve as
  the required distinct intermediate write. For a different-variable
  obligation, equal origins are incompatible with successful mismatch
  preprocessing.
- Keep a link obligation. The intermediate write is already known, and
  the alias now connects the earlier read to the same source as the
  final read.
- Preserve an already equal-register fact through substitution. In
  particular, Rule 6 can legitimately produce an equal-register hidden
  fact before any copy is examined.

The difference is observable on two short runs. With one write into
`a`, followed by `b := a` and reads from `b` and `a`, the copy must
cancel the speculative obligation. Insert a distinct write to `x`
between those reads on the reading thread, and the earlier read from
`b` now provides the missing happens-before hop from `w` to that write.
The link must survive the copy in this second run.

## Verification scope

Lean proves that, after successful preprocessing, the revised
single-tuple saturation for WRA reports no `Unsafe` exactly when all
initialized runs satisfy WRA. It also proves that a finite tuple space
has a saturated round giving that verdict. The theorem is about the
formal rule system. The correspondence with the Rust implementation
and the runtime bound are separate from that proof.
The original theorem and proof outline are in the version at `eaacd60`.
