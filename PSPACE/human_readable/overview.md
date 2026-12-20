# The DFA-intersection reduction

[Theorem 4.3, §4.1](../../RAFormalization/PSPACE/Correctness.lean) is the
lower-bound argument for Theorems 4.1 and 4.2. Lean proves the equivalence
between a common word and a cycle in a fresh execution graph. For **machine
consistency**, the exact conclusions of `modelsRA_iff` and `modelsSRA_iff`
are

> The constructed machine satisfies the model if and only if every
> initialized run has a reads-from graph and the intersection is empty.

These are correctness results about the construction. The full PSPACE-hardness
and PSPACE-completeness theorems are not claimed. The [reading guide](guide.md)
explains how to inspect the statements.

## §2 · Definitions 1–6 and Lemma 2.3

[Machine.lean](../../RAFormalization/Machine.lean) gives the operations and
[Trace.lean](../../RAFormalization/Trace.lean) gives the observations.
Each read selects a prior ordinary write of the same variable and value.
Figure 6 tests reachability **after** adding the read's program-order and
reads-from edges. Definition 4 checks RA per variable and SRA on the union.
Both tests coincide for one variable. Definition 5 quantifies over all
initialized runs, including prefixes.

Lemma 2.3 is proved for both models in
[Differentiation.lean](../../RAFormalization/Differentiation.lean).
Differentiation requires different write values per variable. The witnesses
used below additionally keep all writes distinct from the initial value.

## §4 · Theorems 4.1 and 4.2

Theorems 4.1 and 4.2 state PSPACE-completeness for RA-Cons and SRA-Cons.
The lower-bound construction has one variable. Its RA proof therefore
also gives the SRA claim by `Graph.ra_iff_sra_unit`.

## §4.1 · Definition 7 and Theorem 4.3

1. **DFA intersection and normalization, pp. 33–34.**
   `IntersectionNonempty` asks for a single accepted word. For a nonempty
   family, `normalized_intersection` gives each DFA a unique final state
   by using the same fresh end marker. [Construction](construction.md)
2. **Initialization, pp. 34–35 and Figure 13.** Each thread first writes
   to its predecessor's start register and then to its own final register.
   A single nil write follows. `execute_initialization` proves the path,
   store and event order.
3. **Shifting and output, pp. 35–36.** Each round uses one letter and
   guesses one state per DFA. `shift_effect` computes the exact register
   update. `initialized_commonWord_iff_final_tokens` characterizes the stores
   reachable at the output boundary. [Shifting](shifting.md)
4. **Common word to cycle, pp. 36–37 and Figure 14.**
   `commonWord_has_output_run` realizes the reads. Each read takes the first
   write of the next thread. The local coherence edges and program order
   close a cycle by `successor_output_cycle`. [Execution graphs](execution-graphs.md)
5. **Cycle to common word, p. 37.** `classify_run` covers every finite
   prefix. `cycle_implies_commonWord` proves the converse by ordering the
   writes starting just after any rejecting thread. Every graph edge would
   then increase in rank. [Converse](converse.md)

`intersection_iff_RA_cycle` and `intersection_iff_SRA_cycle` combine the two
directions for graphs of runs with distinct positive natural-number writes.
The machine results transfer to any unbounded domain by finite encoding.

## Scope of the reduction

The family has at least one DFA. `dfarm_wellFormed` uses a finite alphabet
enumeration and proves finiteness and reachability. It gives no polynomial
size or construction-time bound. The machine statements retain graph existence
as a conjunct because Definition 5 also covers runs on which graph construction
does not succeed. The §4.2 space upper bound lies outside this reduction.
