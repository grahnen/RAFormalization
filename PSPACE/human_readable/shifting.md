# Shifting invariant

`shift_effect` in
[DFAReduction.lean](../../RAFormalization/PSPACE/DFAReduction.lean)
calculates the store after a single DFA block. The successor
register receives the chosen source value. The other registers
of that DFA receive nil. The nil register and the registers of
other DFAs keep their values. The block emits no observable events.

## From a common word to a run

[Shifting.lean](../../RAFormalization/PSPACE/Shifting.lean) uses
`roundWord w a k i` at the boundary before DFA `k`. It is `w ++ [a]`
for DFAs already processed this round and `w` for the others.
`follow_letter` chooses the DFA's current state and moves its token to
the state reached on the symbol. In the induction on `k`, the
other DFAs' token registers are unaffected. After all DFAs have
advanced, they have consumed the same word. `execute_word` repeats
this argument for the whole word and takes the epsilon edge to
output.

## From the tokens at output to a common word

`track_letter` permits any state guess. If the successor
register contains the token afterward, the guessed register must
have contained it before. Every other register received nil, whose
value differs from the token. Induction therefore says that any
surviving token is in the state obtained by reading `roundWord`.

`output_tokens_have_word` applies this invariant to a path from
`q_main` to output. A token in a final-state register means that
the common sequence of chosen symbols reaches that DFA's final state.
When every final register contains its token, the word is accepted
by every normalized DFA. `initialized_commonWord_iff_final_tokens`
uses this argument and `execute_word` to prove the equivalence for
the store obtained after initialization.
