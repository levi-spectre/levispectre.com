Lean 4 check of the proofs in "Unboxing one-boxing"
===================================================

Files (each stands alone)
  NoUpdate.lean              section 3, the passage after the proof: the no-update lemma
  Unboxing.lean              section 4: the two sides of the ticket, the tails price, the book

The rest of the paper
  The paper's other calculations are those of "Your proof", and they are stated in its Lean
  files, at https://levispectre.com/your-proof-lean.html
  - The proof, steps (1) to (5): YourProof.lean.
  - The train and Jill: Cases.lean.
  - Section 4, the ticket's worth at any price, (6), evidential decision theory's price of 1/5,
    and (7): Displays.lean and Cases.lean.
  - Section 4.1: OneBoxing.lean.
  The comments in those four files quote the sentences of "Your proof" and give its section
  numbers.

What is checked
  - Section 3, after the proof (NoUpdate.lean). In the second measure, with the recording's
    values, being awakened on Monday or on Tuesday takes place on each of the four outcomes, it
    has the value 1, and heads given it is 1/2. Being awakened on Monday and being awakened on
    Tuesday both take place on tails, so they are not a partition there, each gives heads the
    ratio 1/3, and heads has 1/2. The two cells of your measure are a partition, each gives
    heads 1/3, and heads has 1/3. Each of the four outcomes has a third of at least one cell,
    and both cells have a positive value. An event of the recording's algebra that is certain at
    the waking takes place on all four outcomes and has the value 1 in the second measure too.
    So for every such event, heads given it is 1/2 in the second measure, and that is not the
    1/3 of your measure.
  - Section 4 (Unboxing.lean). What the buyer and the seller of the ticket each have on heads
    and on tails. Selling the ticket at a price x is the same as buying, at 1 - x, a ticket that
    pays 1 on tails. In your measure heads has 1/3 and tails 2/3, and the ticket on tails is
    worth 0 exactly at 2/3. The book in Amin's case: the first bet is worth 1/2 at the coin's
    1/2, 'deal' as the book counts it is worth 1, the two bets together lose 1 on heads and 1 on
    tails, and the improved bet is worth -1.

What the files assume, said plainly
  - Measures are finitely additive, on an algebra of events, with rational values.
  - Your measure at a waking is on six points. A point is an outcome of the coin and the ball
    together with a day on which that outcome has a waking. Each cell has three points, with a
    third of the cell on each. The value of the first cell is a parameter q, and every theorem
    about your measure holds at every q strictly between 0 and 1.
  - In NoUpdate.lean, 'nothing learned' is written as: every event of the recording's algebra
    that is certain at the waking has the value 1 in the second measure too.

How to run it
  1. Install Lean 4 (https://lean-lang.org). The files were checked with version 4.36.0.
  2. Run each file by itself:
       lean NoUpdate.lean
       lean Unboxing.lean
  Each run should end without any error or warning. It prints, for the results named at the end
  of the file, the axioms they rest on: propext, Classical.choice, Quot.sound, or fewer of
  these. These are the axioms of Lean's standard logic. No library beyond Lean's own is used.
  The lines each run should print are in the files expected_output_*.txt.

How to read it
  Each theorem carries a comment naming the display or the sentence of the paper that it
  states. Lean certifies that each statement follows from the hypotheses written in front of
  it. Whether a statement says what the paper's sentence says is for the reader to check, by
  reading the two side by side.

The letters
  As in the paper: the Greek letter pi is your measure, and Pr is the second measure, with the
  recording's values.
