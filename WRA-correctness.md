# Correctness argument for the revised WRA rules

This argument concerns the WRA pass, before the checker adds rules for RA or SRA.
It assumes the two preprocessing checks have succeeded, the initial state is
specified, and the graph is restricted to reachable states. It uses fresh
identifiers per write, so a read's source is precisely the write whose identifier
is in the register at the read. Copies preserve identifiers. The original data
values can be recovered by projecting the identifiers back to the values supplied
by the run, keeping the same reads-from choices. A differentiated counterexample
uses the identifiers as distinct values.

A violation has the form
`w --hb--> m --hb--> r --rf^-1--> w`, where w and m write the variable read by r.
The backward search follows a concrete suffix of a control path. A fact at a cut
tracks a register whose value will be read at r and either a thread with a later
event on the selected path or a register whose value will be read on that path.
The endpoint of a fact stays fixed along each application of a rule. Branches
are existential, since each rule used in the WRA pass requires one preceding fact.

## Soundness

The thread forms have these meanings at the cut.

- A visible fact has a continuation from that thread to r. An event in the
  thread immediately before the cut can join that continuation by program order.
- An exposed fact has a continuation from that thread through a write m on x
  to r. The tracked value for r survives the write m and has a different origin.

A register in the thread position represents a reads-from edge waiting for its
source. There are four relevant cases.

| Fact | Meaning of the outstanding read |
| --- | --- |
| Visible, register position | A read on a different variable is on the continuation to r. |
| Exposed, different registers | A read on a different variable leads to the established m, or a read on x leads to r and its source still has to be identified as a distinct m. |
| Exposed, equal registers | An earlier read of the final source leads to an established m. |
| `wra_link` | An earlier read on x leads to an established m. The register in the second position may or may not hold the final source. |

Rule 1 establishes the visible continuation. Rule 2 replaces a thread
continuation by a read that can reach it via program order. Rule 3 discharges
that obligation at the write supplying the read. The variable of that write
matches the earlier read by preprocessing, so Rule 3 can discharge only the
different-variable obligations. Rule 4 uses a write to x on a visible thread
continuation as m. In the register case it identifies the source of an
outstanding x read. If an intermediate write was already established, the
source write either gives a new intermediate write or reaches the established one.
The write is to a register different from the tracked final register, whose
source is already present before the write. Fresh write identifiers make the
two sources distinct. Rule 5 introduces the search for an intermediate write
via an earlier x read. With an exposed thread continuation, the additional
`wra_link` rule also records the option of retaining the existing intermediate
write. Rule 6 directly records the case in which the earlier x read already
uses the final source register.

Transparency carries the facts across reads and across writes that overwrite
neither tracked register. The copy rule changes each register to its pre-copy
location. If this first makes two register positions coincide, an outstanding
search for a distinct intermediate write through that register cannot succeed.
A different-variable read cannot alias the final source on a well-formed path.
An equal-register exposed fact established by Rule 6 and a `wra_link` fact
already have an intermediate write, so the copy keeps them. The latter can
become equal at the copy, which supplies the connection from the final source
to the earlier read. Lean checks the store substitution and this distinction
in `RevisedWra.lean`.

At a failure transition the source write supplies the final read. The exposed
thread case joins the path to the intermediate write by program order. The
equal-register exposed and `wra_link` cases join it by reads-from to the earlier
read. Distinct-register obligations cannot report failure. Each case yields the
forbidden pattern. Reachability lets us prepend an initial path to the reported
transition.

## Completeness

Take a forbidden pattern in a differentiated run. Expand its two
happens-before segments into program-order and reads-from steps, and take
as m the last write on x strictly between w and r on this path. Scan backward
along the run, tracing both register origins through copies.

Between r and m, Rule 1 seeds the final read. Follow each program-order step
by keeping the downstream thread, and each reads-from step by recording the
downstream read's register and discharging it at its actual source. Every
reads-from step in this suffix whose source is strictly after m has a source
on a variable different from x, by the choice of m. Thus Rules 2 and 3 can
follow it. Its register and the final register cannot alias while these two
values are both being tracked, since their sources write different variables.
At m, Rule 4 identifies the x write. If the path leaves m by reads-from,
Rule 5 first marks the downstream x read and Rule 4 resolves it at m.
This pending obligation cannot alias the final value, since m differs from w.

Between m and w, continue backward with the intermediate write established.
A different-variable reads-from step again uses Rules 2 and 3. A same-variable
step uses `wra_link`, or Rule 6 if its downstream read already uses the final
register. If its source lies strictly after w, Rule 4 resolves the register
obligation at that source and restores the thread form. If the source is w,
the registers necessarily trace back to the same destination at w. The link
survives this identification and the equal-register failure rule applies.
If the path starts from w with program order instead, the thread form
triggers failure at w. In all cases, writes skipped by the search do not
overwrite a register whose value must survive to a selected read, so
transparency applies. Finitely many control states and tuple arguments make
these individual derivations reachable in fixed-point saturation.

Lean now checks the two directions for the revised single-tuple rules on
initialized machines. `Algorithm2.modelsWRA_iff_no_report` requires successful
preprocessing, expressed as the existence of a valid reads-from graph for each
tagged run. `Algorithm2.modelsWRA_iff_no_saturated_report` also proves that a
finite enumeration of the tuple space admits a saturated round at which the
same verdict can be read. The Rust implementation and the runtime bound are
outside these theorems.
