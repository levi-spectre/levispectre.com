Lean 4 check of the proofs in "Unboxing one-boxing"
===================================================

Files (each stands alone)
  YourProof.lean             section 5: the proof, steps (1) to (5)
  NoUpdate.lean              section 5, display (N): the no-update lemma
  Unboxing.lean              section 6: the two sides of the ticket; section 6.4: the book
  PricesAndAppendix.lean     sections 6 and 7: the prices, Lemmas 1 and 2, and the Appendix
  OneBoxing.lean             section 2: the punishing predictor, the mixture, the coin
  ThreeLevels.lean           section 7.2: the proportion that Jeffrey's version needs

What is checked
  Section C of the paper's Appendix pairs the places of the paper with the theorems that state
  them.
  - Section 2 (OneBoxing.lean). Acting against the recommendation gets more. A rule that takes
    the arrangement into account has no recommendation it can keep, and two boxes is kept. With
    the full weight on the one-boxing rule it never settles. With the weight halved each time it
    settles on two boxes at any given prize.
  - Section 5 (YourProof.lean, NoUpdate.lean). Heads has 1/3 at the waking, and no measure that
    meets the assumptions and the construction gives it another value. An event of the
    recording's algebra that is certain at the waking has the value 1 in the second measure too.
  - Section 6 (Unboxing.lean, PricesAndAppendix.lean). The two sides of the ticket are worth the
    same exactly at the price that is the probability of heads. Evidential decision theory's
    price is 1/5, and it gives 1/3 only with heads at 1/2. Lemmas 1 and 2. The book of bets and
    the improved bet.
  - Section 7 (PricesAndAppendix.lean, ThreeLevels.lean). The price of Jeffrey's version at any
    import and any value for heads, and the test for artificial agents.

How to run it
  1. Install Lean 4 (https://lean-lang.org). The files were checked with version 4.36.0.
  2. Run each file by itself:
       lean YourProof.lean
       lean NoUpdate.lean
       lean Unboxing.lean
       lean PricesAndAppendix.lean
       lean OneBoxing.lean
       lean ThreeLevels.lean
  Each run should end without any error or warning. It prints, for the results named at the end
  of the file, the axioms they rest on: propext, Classical.choice, Quot.sound, or fewer of
  these. These are the axioms of Lean's standard logic. No library beyond Lean's own is used.
  The lines each run should print are in the files expected_output_*.txt.

How to read it
  The comments in the files, and section C of the Appendix, say what each theorem states. Lean certifies that each statement follows from the hypotheses written in front of
  it. Whether a statement says what the paper's sentence says is for the reader to check, by
  reading the two side by side.

The letters
  As in the paper: the Greek letter pi is your measure, and Pr is the second measure, with the
  recording's values.
