# WRA · correspondence and missing steps

The reference is *The complexity of verifying the release-acquire semantics
over register machines*, SI TCS 2026, revision `4ffd51c`. Page numbers
are the manuscript's printed pages. Source paths below are relative to
`RAFormalization/` in the repository root. A proposed manuscript correction
is identified explicitly. No manuscript source has been edited.

## Definitions shared by both proofs

| Reference | Formalization and location | Why the choice is needed |
| --- | --- | --- |
| Definition 1, pp. 7–8 | `Machine.lean` separates state names from `Machine.state` in `Execution.lean`. Actual states are the initial state and both endpoints of transitions. `Machine.WellFormed` requires a finite register list, a finite transition list and a path to each transition source. | The ambient name type may contain unused names. `Machine.states_finite_reachable` proves that exactly the actual states form a finite reachable set. Any reachable noninitial state is a transition target. Threads and variables in the analysis are drawn from the finite labels. |
| Figure 4 and Definition 2, pp. 8–13 | `Path` stores the control choices. `execute`, `replay` and `events` reconstruct configurations and observations. Every input pair has a payload field, ignored for reads and copies. `Unit` is used for paths where only operations matter. | The register file and observed read value are determined by the prefix. Data independence permits erasure of unused payloads. `DecidableEq R` implements register updates and is available classically. |
| §2.3.1, pp. 11–12 | `Execution.Vertex` and `label` represent the threadless initial write on each variable and the ordinary occurrences. `ReadsFrom` selects ordinary writes only. Equal event labels at distinct positions remain distinct. | §2.3.1 explicitly adopts the no-initial-read convention for verification. Figure 6's membership condition alone could also select an initial write. Allowing that option defines another problem. The nil thread in §4.1 is an ordinary thread. |
| §2.3.1 and Figures 6–7, pp. 12–14 | `Graph.co` stores **generated pco edges** per variable. `Execution.build` starts with empty relations and tests the primed union, excluding the selected write according to the Figure 6 caption. `build_eq_traceGraph` proves equality of the three relations for a valid source choice. | The abstract partial order description additionally calls init the least write. Figure 6 adds no such edges on a write. Lean uses the operational edge set for Definition 5. Under the adopted convention dummy vertices are isolated. Adding outgoing least-element edges alone cannot close a cycle because no edge enters an initial vertex. A general equivalence with every abstract partial or total order is not asserted. |
| Definitions 4–6, pp. 15–16 | `Graph.lean` uses nonempty reachability. `traceGraph_forward` implies acyclic hb. `Semantics.lean` requires an existing consistent choice of rf for each initialized run. | The surrounding text requires acyclic hb, automatic for generated graphs. Definition 5 uses a singular graph despite nondeterministic source selection on unrestricted runs. The existential reading agrees with the preceding satisfaction convention. It rejects graph construction failure. On differentiated traces `ReadsFrom.unique` removes this choice. Lemma 2.4 on extending to total coherence is outside this proof. |
| Lemma 2.3, p. 17 | `Differentiated` compares writes only on the same variable. `tag` numbers all transitions starting at 1. `Differentiation.lean` encodes the finite observed set in the original unbounded domain, preserving zero, and decodes before erasing tags. | The fresh witness distinguishes even writes on different variables and separates initial contents. This is a construction inside the proof. The definition of differentiation remains the per-variable condition. Forgetting tags preserves a chosen graph and need not preserve uniqueness. No finite-domain version of the fresh-value argument is used. |

## §3.1 and Appendix A · Proposition 3.2

**Location.** `WraConditions.lean`, `GhostRead`, `PriorWrite`,
`NoHiddenRead` and `Machine.modelsWRA_iff_three_conditions`.

**Interpretation.** Clause 1 means a prior assignment to the read register,
including a copy. Clause 2 compares the value currently in the register with
a prior write on x, possibly to another register. The register's last
assignment may itself be that write, as Appendix A explicitly allows.
A literal requirement for a second assignment strictly after the supplying
write would exclude a direct write followed by a read. The first two
clauses quantify over all prefixes. Clause 3 uses the differentiated-run
convention following Lemma 2.3. In the reverse implication clause 2 already
provides support for every read, so clause 1 need not be used again.

**Additional step.** `PriorWrite.graph` constructs one matching source for
every read by induction followed by choice. This supplies the graph required
before clause 3 can be applied. `WraOrigins.lean` and `WraPreprocessing.lean`
also give the separate register-origin characterization `MatchingOrigins`.
An assigned register may hold a value copied from an untouched register.
`GhostRead.initialOrigin` is consequently one-way. The proof never identifies
`GhostRead` with `ReadsInitialOrigin`.

## §3.2 · Figures 9–10, Propositions 3.3 and 3.4

**Literal rules.** `WraPreprocessingRules.lean` reads register and variable
places by their types. The figures print register before variable, while
Definition 1 prints variable before register. The caption's inequalities
apply to the metavariables appearing together. Rule 7 has the guard
a ≠ b for a := b and no guard on the tracked register c.

**Where the equivalences stop.** If c = a, Rule 7 can propagate an
overwritten destination unchanged. For instance, write b, copy a := b,
then read a. Rule 7 propagates a across the copy, and Rule 6 propagates it
past the write to b. Figure 9 can report the initial state even though
the read receives the written value. Prepending a write on a different
variable to a gives the corresponding Figure 10 report. Conversely, the
caption's a ≠ b prevents propagation across a self-copy, a legal ε step
under Remark 2.2. The detection implications `GhostRead.detected` and
`MismatchUnsafe.detected` and the pass-to-graph theorem consequently
require distinct copy operands. No soundness equivalence is claimed.

[PreprocessingChecks.lean](PreprocessingChecks.lean) checks both directions
against the active rules. The namespace `Destination` establishes reports
without the corresponding reads. The namespace `Identity` establishes
the reads without reports.

**Proposed correction.** In both Rule 7s require c ≠ a. Permit an identity
copy to propagate every fact, including a itself. The precise transfer on
values is `predecessor` in `WraOrigins.lean`. If Proposition 3.3 concerns
initial provenance, say so in §3.2.1. If it concerns only absence of an
assignment to the read register, keep the direct `GhostRead` definition
and use a separate test for that condition. The active Figure 9 and 10
relations retain their displayed guards.

## §3.3 · Lemma 3.5 and Propositions 3.6–3.7

- `WraPrefixes.lean` converts the earliest observable violation into a
  control prefix ending in the read. It restricts the **same** rf relation
  to that prefix. Copies count as transitions and contribute no event.
  `Machine.violating_run` states the read-source premise of §3.3 explicitly.
  Without graph existence, failure of Definition 5 need not supply a cycle.
- Proposition 3.7, p. 26, displays single po ∪ rf edges on both sides of
  the middle write. `SplitRunWitness` in `WraSpec.lean` retains them.
  `SplitRunWitness.badWitness` proves sufficiency. Example 3.8 itself
  reaches e₅ from e₂ through e₃ and e₄. The two endpoints are on different
  threads and e₅ reads e₁, so that segment has no direct edge.
  The detection proof uses the paths of Definition 4 and the explanatory
  text below Proposition 3.7. A manuscript correction would put a positive
  closure on both displayed unions. The literal existence assertion for
  the two direct edges is unproved.
- `Reach.lastMarked` in `WraWitnessPath.lean` chooses the last x-write
  **on the selected path**. `Timeline.complete` proves the last edge is po
  by uniqueness of the read source. This normal form prevents a later
  x-write on the selected suffix from forcing an earlier change of status.
  It works on any witness, so detection need not minimize the run first.

## §§3.4–3.5 and Appendix B · Algorithm 2

| Paper step | Treatment and location | Reason or clarification |
| --- | --- | --- |
| Figure 11, pp. 26–29 | `Algorithm2.lean` uses target, cursor, variable in the displayed tuple order. A cursor is a tagged sum. The side conditions of Rules 1–7 constrain a and b or x and y when both appear. | The prose lists the Cartesian factors in reverse order. Typed fields avoid identifying a register with a thread of the same name. |
| Rules 4–6, Lemmas 3.11–3.12, B.10 | `Scan.intermediate` can enter hidden. `Scan.pending` preserves status. `Scan.sameSource` requires hidden already. | Figure 11 controls the implementation. The prose crediting Rule 5 with introducing hidden should name only Rule 4. A read cannot serve as the intermediate write. |
| Rules 8, 8′ and 9, B.3–B.4 | `writeTransparent` requires the destination differ from both tracked register positions. Reads are transparent. Copy substitution acts on both slots and permits coincidence. | The heading says the operation must leave the stored information unaffected. Rule 8's display alone omits the inequalities. Spell them out there. B.4's blanket distinctness is not assumed, since Rule 6 explicitly allows equal slots. |
| Lemmas 3.10–3.11, B.1–B.9 and B.11–B.12 | `WraDerivation.lean` keeps a shared suffix. `WraGraphInvariant.lean` uses an anchor event at or after a cut. `To` allows equality at that anchor. `Committed` requires a strict path from the intervening write to the final read. | The seed can select the read itself. Requiring a prior event inside the suffix would lose Rule 1. B.6–B.9 also use reflexive reachability. The final forbidden pattern still uses two strict paths. The individual pointwise iff statements are not proved. |
| Completeness and Lemma 3.12 | `WraReplayGraph.lean` and `WraConcreteTimeline.lean` convert between observable indices and positive transition positions. `WraScanCompleteness.lean` rewinds gaps by surviving register origins. `WraTimeline.lean` combines the two converse inductions in `Ready`. | A silent copy changes a register even though no graph vertex represents it. Both cursors must refer to the same suffix. The conclusion is existence of a report somewhere, without a per-state equivalence for arbitrary q. |
| Proposition 3.9 | `modelsWRA_iff_no_report` assumes `ValidGraphs`. `correct_after_preprocessing` obtains it under the stated copy restriction after both passes. `modelsWRA_iff_run_checks` instead uses the semantic predicate `MatchingOrigins`. | These three contracts distinguish the §3.3 premise from the literal preprocessing algorithm. Reachability in `Unsafe` is discharged by `unsafe_iff_rule7`. |
| Algorithm 2, §3.6 | `WraSaturation.lean` uses simultaneous monotone rounds from the read seeds. `WraCorrectness.lean` enumerates derivable coordinates from actual transitions and takes a maximum round. | This proves saturation and the Rule 7 answer at one finite round. It does not formalize an in-place scheduler, early return, executable running costs, Proposition 3.13, or the full time bound of Theorem 3.1. |

## Corollary B.4 · Omitted from the Lean argument

**Dependency check at 4ffd51c.** In `appendix.tex` lines 270–275, the
paper derives B.4 from B.3 and B.2. There is no subsequent explicit
reference to B.4. The proof of B.5 invokes B.3 for copies (line 305),
and B.8 invokes B.2 for overwrites (line 455). Appendix B.3, the section
on Unsafe, itself uses hidden(a, a, x) at line 611. The text does not
support attributing a later named proof step to B.4.

**Why B.4 cannot be assumed.** On one thread, write 1 to a on x,
read a on x, write 2 to b on x, then read a on x, with a ≠ b.
The first violation is at the last read. Rules 1 and 4 give hidden(a, θ, x)
just after the first read. Crossing that read by Rule 6 gives hidden(a, a, x)
just before it. The secondary register holds the final read's value.
Also, substituting a copy source in both slots under Rule 9 can merge
two register names. Neither preservation of the target value nor correct
copy substitution implies that the slots stay distinct.

**Precise replacement.** At a given cut, if the target register stores
write position w and the cursor register stores write position i, then
w ≠ i implies the two registers differ. This follows by evaluating the
same store at equal arguments. In `WraTimeline.lean`, the local proof
`neqReg` in `Timeline.ready_of_rf` supplies this implication. For a hidden
read on x, `ScanRun.prepend_hidden_read` in `WraScanCompleteness.lean`
permits either case. `Timeline.register_gap` follows both dependencies
through intervening copies. At the source, `Timeline.written_register`
identifies its destination and `ready_rejects` accepts the equal-register
case of Rule 7. The manuscript can replace B.4 with the conditional claim
and use the two cases when discussing propagation in B.8 and B.12.
