# Release-acquire formalization

Lean 4 proofs accompanying *The complexity of verifying the release-acquire
semantics over register machines*, SI TCS 2026. The references use
[revision 4ffd51c](https://github.com/grahnen/CCConsistency/blob/4ffd51c88dde20e9c4419c59c7e2a29173460b59/SI%20TCS%202026/SI_TCS_main_RA.pdf).

| Part | Paper order and theorem coverage | How to read the proof | Lean entry point |
| --- | --- | --- | --- |
| WRA | [Overview](WRA/human_readable/overview.md) | [Guide](WRA/human_readable/guide.md) | [Algorithm 2](RAFormalization/WraCorrectness.lean) |
| DFA intersection | [Overview](PSPACE/human_readable/overview.md) | [Guide](PSPACE/human_readable/guide.md) | [Reduction](RAFormalization/PSPACE/Correctness.lean) |

Run `lake build` at the repository root with Lean 4.25.2. The library
uses Lean's standard library. Each guide also gives the command for
checking its proof separately.
