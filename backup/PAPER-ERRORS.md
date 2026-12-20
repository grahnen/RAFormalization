# Errors in the SI TCS paper

References follow `SI_TCS_main_RA.pdf` and its active TeX sources in `SI TCS 2026`.
Each sequence below describes a linear machine whose runs are all prefixes
of the sequence, including the whole sequence.
`W_A(x,a)` writes a value of variable `x` into register `a` on thread A.
`R_A(x,a)` reads it. Use fresh nonzero writes unless values are specified.
For a machine claimed to satisfy WRA, the indicated source choices work even
if write values repeat.

## Execution graphs and consistency

### Figure 6 cannot generate the coherence edges used in Sections 2–4

In `overview.tex:745`, the read rule tests whether an old write reaches
the new read in `(po ∪ rf)⁺`. Neither old relation contains an edge into
the new occurrence. Starting from the empty relation, `pco` stays empty.
For example, consider

```
W_A(x,a)   W_A(x,b)   R_A(x,a)
```

The second write must precede the first in coherence according to the
explanation in Section 2.3.2. The displayed rule adds no edge. Definition 4
then accepts the graph under RA and SRA while WRA rejects it. The coherence
cycles used by the hardness construction also cannot arise.

Use `(po′ ∪ rf′)⁺` for the reachability test. Keep the caption's exclusion
of the source write itself.

### The generated constraints need not form a partial order

Section 2.3.1 requires `init_x` to be least. Even a single write to `x`
leaves `pco` empty under Figure 6, with no edge from `init_x` to that write.
The following further problem arises **with the read update described in
the prose**, after the preceding correction.

```
W_A(x,a)   W_B(x,b)   R_A(x,b)   R_B(x,a)
```

The two writes are unordered by happens-before, so the graph passes WRA.
The reads force both `a → b` and `b → a` between the writes. No strict
total order extends these constraints. This refutes the WRA extension
claim in Lemma 2.4 under the intended update.

Distinguish generated constraints from an actual coherence order. Include
the initial-write comparisons explicitly or by convention. Restrict the
extension claim to RA and SRA, or add acyclicity of the per-variable
constraints for WRA.

### Figure 3 contradicts the no-initial-read convention

The caption claims that both machines in Figures 1 and 3 satisfy WRA.
Both allow `R_θ(x,b)` immediately at the initial state. Under the
convention used in Section 3 there is no eligible source write. Figure 9
also flags the initial state immediately. Qualify the claim by the
initial-read policy or change the examples.

## PSPACE lower-bound construction

The initialization phase in `ra_sra.tex` writes only the initial and
final registers of each DFA and the distinguished nil register. A first
shifting round can copy from an untouched register into a final register.
This yields a run without a reads-from graph under the no-initial-read
convention, independently of the coherence update.

Take unary DFAs for even and odd lengths, with a termination symbol
and a unique final state in each. In the first round, choose the
termination symbol and guess the odd state of the odd DFA. Its register
still contains the initial value, which is copied to the final register
and read in the output phase. With distinct nonzero inputs for every
write, no write can supply that read. The DFA languages are disjoint, so
this run refutes the implication from RA violation to DFA intersection
non-emptiness. [Lean counterexample](RAFormalization/PSPACE/InitialRead.lean)

The repaired construction supplies the nil write's value to every DFA
register before installing the two tokens for each thread. With the primed
coherence update, Lean proves that the repaired machine violates RA over
natural-number payloads exactly when the nonempty family of DFAs shares a word.
[Repaired reduction](RAFormalization/PSPACE/Repaired/Machine.lean)

## Preprocessing

### Proposition 3.2, condition 2 excludes a direct write followed by a read

In `W_A(x,a) R_A(x,a)`, the only candidate write is the one preceding the
read. The suffix ρ₁ **after** that write contains no assignment to `a`.
The run satisfies WRA. Include the selected write when testing the last
assignment, or state that the read takes its value from this write,
possibly through copies.

### Figures 9 and 10, rule 7 makes Propositions 3.3 and 3.4 false

For `a := b`, the only printed inequality is `a ≠ b`. Rule 7 therefore
preserves a fact about `c = a` across an overwrite of `a`.

- **Figure 9** — `W_A(x,b)   a := b   R_A(x,a)`. Rules 1, 7 and 6
  propagate `a` to the initial state. Rule 2 reports a ghost read even
  though the read returns the write into `b`.
- **Figure 10** — `W_A(y,a)   W_A(x,b)   a := b   R_A(x,a)`.
  The first write prevents the ghost report. Rule 7 preserves `(a,x)`
  and rule 6 carries it across the write into `b`. Rule 2 reports a
  mismatch at the write to `y`, whose value was overwritten.

Require `c ≠ a` in both rule 7s. Rule 4 handles the destination.

### The copy side conditions block silent steps

Remark 2.2 explicitly permits `b := b`. The inequalities in Figures 9–11
exclude all copy rules for this operation. For example, `b := b   R_A(x,a)`
reads an untouched register but cannot propagate a fact to the initial
state. In `W_A(x,a)   W_A(x,b)   b := b   R_A(x,a)`, Algorithm 2 misses
the intervening write for the same reason. Allow identity propagation
across self-copies or eliminate those silent steps before analysis.

## WRA witnesses and Algorithm 2

### Propositions 3.6 and 3.7 place the wrong constraints on the writes

In `W_A(x,a)   W_A(x,b)   R_A(x,a)`, the write `w` supplying the
read is first. It has no incoming happens-before edge. Proposition 3.6
places this same `w` in the middle of `[W] · hb · w · hb · rf⁻¹`.
The middle write should be a different write `w′` on `x`.

Proposition 3.7 requires single `po ∪ rf` edges in its displayed bullets.
Consider the following machine, which passes both preprocessing checks.

```
W_A(x,a)   W_A(y,c)   R_B(y,c)   W_B(x,b)   R_B(x,a)
```

Only the final read violates WRA. The first write reaches the second
write on `x` by `po, rf, po`. There is no direct edge between those
writes. The first write is on a different thread and the target is a
write. Use `hb = (po ∪ rf)⁺` on both forward segments as in Definition 4.
Keep the single reverse `rf` edge.

### Proposition 3.9 and Lemma 3.12 admit false positives

Both examples pass Figures 9 and 10 as printed. Each machine satisfies WRA.

**Figure 11, rule 6, second branch**

```
W_B(x,b)   W_A(x,a)   R_B(x,b)   W_B(x,b)   R_B(x,a)
```

Rules 1 and 4 yield `hidden(a,B,x)` after the first read. Rule 6 turns
the read from `b` into `hidden(a,a,x)`. Rule 7 then flags A's write.
A's write reaches only the final read. It has no path to B's intervening
write. The earlier read obtains its value from B's first write.

**Figure 11, rules 5 and 9, independently of rule 6**

```
W_A(x,b)   W_A(x,a)   b := a   R_B(x,b)   R_B(x,a)
```

The first write initializes `b` so that even the printed ghost check
passes. Both reads take the second write. Rules 1 and 5 produce
`hidden(a,b,x)`. Rule 9 substitutes `a` for `b`, producing
`hidden(a,a,x)`, and rule 7 flags the second write. No later write exists.
This also contradicts Proposition B.10 in Appendix B. The input guaranteed
for the earlier read is the same write that supplies the final read.

A correction must distinguish a search for a **distinct** intermediate
write from an attempt to reach an **already established** intermediate
write. The first search fails when the registers turn out to share a
source. In the second case the shared source can establish a real path.
Deleting the second branch of rule 6 alone leaves the second example.

### Figure 11, rule 8′ can lose a real violation

Applying the figure's global `a ≠ b` to the register case of rule 8′
conflicts with its instruction to preserve every unaffected tuple.

```
W_A(x,a)   R_C(x,a)   R_B(x,a)   W_B(x,b)   R_B(x,a)
```

The source reaches B's write through B's first read. Rules 1, 4 and 6
derive `hidden(a,a,x)` just before B's first read. This fact cannot cross
C's read with the inequality. The surviving B-thread fact cannot flag
A's write. Permit equal-register tuples to cross reads.

### Lemma 3.10 omits a restriction on visible paths

After `W_C(x,a)`, let the only continuation from state q be
`W_A(x,b)   R_B(x,b)   R_B(x,a)`. A reaches the final read via
`rf, po`, and the final value was in `a` at q. Rules 5 and 4 derive
`hidden(a,A,x)`. There is no derivation of `visible(a,A,x)` at q,
since rule 3 requires a different variable. Restrict the converse to
paths that can stay visible, or include the hidden case.

## Data values

### Lemma 2.3 needs the unbounded domain assumed in its proof

Definition 1 says “potentially infinite”. If finite domains are included,
take a two-element domain and a path of three writes to `x` followed by
a read of `y`. Every differentiated run ends before the third write and
satisfies all three models. The complete run has no source write to `y`.
Require an infinite domain for the reduction, as the proof already assumes.

### Lemma 4.4 requires stronger freshness than Section 2.2

Write the value 1 to `x` in `a`, then 1 to `y` in `b`, and read
`y` from `b`. This run is differentiated under Section 2.2. If the
first write is guessed, the value in `b` equals its value, but the
read cannot take an `rf` edge from a write to `x`. Track write origins
or explicitly normalize to globally fresh writes distinct from zero
before using the value-only test.
