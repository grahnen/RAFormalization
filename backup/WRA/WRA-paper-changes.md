# WRA changes from the SI TCS paper to Lean

**Figure 11 needs two changes to its read rules.** Rule 5 preserves the current status. Rule 6 applies only to a read from the tracked register. This leaves Rule 4 as the only way to enter `hidden`, so each hidden fact certifies that the scan has crossed an intervening write. The proof uses just `visible` and `hidden`.

Each example is a machine with one path and all its prefixes. `WA(a)` means thread A writes a fresh value of x into register a. `RB(b)` means B reads x from b. A WRA violation requires a read to take its value from a write w when another write on x lies on a happens-before path from w to that read.

## Figure 11 · Two independent false alarms

The scan goes backward from the final read. In the table, S is the current status, θ is the reading thread, and a tracks the value returned by the final read.

| Rule | Printed | Verified in Lean |
| --- | --- | --- |
| 5, read from b with a ≠ b | From `S(a,θ,x)` derive `hidden(a,b,x)` | Derive `S(a,b,x)` instead |
| 6, starting from `hidden(a,θ,x)` | Reading from a **or b** derives `hidden(a,a,x)` | Only reading from **a** gives this conclusion |

### Rule 5 marks a path hidden too early

```
WA(b)   WA(a)   b := a   RB(b)   RB(a)
```

Both reads take A's second write. No later write exists. The printed backward scan gives

```
visible(a,B,x)  --5→  hidden(a,b,x)  --9→  hidden(a,a,x)  --7→  Unsafe
```

This derivation uses no branch of Rule 6. With the fix, both tuples after the seed stay visible. The first write initializes b so the example passes even the printed preprocessing checks.

**Why the copy must still merge registers.** Insert `WB(b)` between the reads. Now A's second write reaches B's write through the first read, and B's write precedes the final read. Rule 4 has already established `hidden` when the backward scan reaches the first read. Preserving that status catches the real violation.

### Rule 6 invents a connection between threads

```
WB(b)   WA(a)   RB(b)   WB(b)   RB(a)
```

B's first read takes B's own first write. A's write reaches only the final read. Yet the second branch of Rule 6 turns `hidden(a,B,x)` into `hidden(a,a,x)` at the read from b. Rule 7 then flags A's write. Restricting Rule 6 to a removes this false alarm.

## Other conditions used by the proof

- **Rules 8 and 8′** follow the transparency prose. Preserve equal-register tuples across reads and writes that overwrite neither tracked register. In `WA(a) RA(a) RB(a) WB(b) RB(a)`, dropping `hidden(a,a,x)` at A's read loses a real violation.
- **Rule 9** substitutes only in register positions. Self-copies act as identities throughout the analysis. Skipping propagation across `b := b` in `WA(a) WA(b) b := b RA(a)` hides a violation.
- **Figures 9 and 10, Rule 7** need a separate preprocessing guard. Across `a := b`, preserve c unchanged only if `c ≠ a`. Otherwise `WA(b) a := b RA(a)` falsely reports a ghost read. Prepending a write of **y** into a instead produces a false variable mismatch. The copy overwrites that value.
- **Proposition 3.7** uses happens-before paths in Lean, following Definition 4. In `WA(a) RB(a) WB(b) RB(a)`, A's write reaches B's write through B's first read. No single program-order or reads-from edge connects the writes.

[Lean theorem](RAFormalization/WraPreprocessing.lean) · [Proof outline](WRA-correctness.md) · [Full rule audit](WRA-rule-audit.md) · [Other paper errors](PAPER-ERRORS.md)
