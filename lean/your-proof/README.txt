Lean 4 check of the proofs in "Your proof, here and now"
==========================================

Files (each stands alone)
  YourProof.lean             the main proof, Sure Thing, section 5.1, the models
  EveryBias.lean             section 2.1, the proof and the wrong value at any bias
  Displays.lean              the paper's other numbered displays, and numbers given in the text
  OneBoxing.lean             the skeleton of section 4.1
  Cases.lean                 the cases of the paper as finite models, with their values
  YourProof_any_field.lean   YourProof.lean with values in any ordered field
  Displays_any_field.lean    Displays.lean with values in any ordered field
  EveryBias_any_field.lean   EveryBias.lean with values in any ordered field
  AlgebraicProof.lean        section 6, the algebraic proof at any coin and any urn, and the places that use it
  AlgebraicProof_any_field.lean   AlgebraicProof.lean with values in any ordered field

What is checked
  - The Sure Thing theorem, for any finitely additive probability measure on any algebra of
    events.
  - The main proof of the paper, steps (1) to (5): from the recording's values (the coin at 1/2,
    the ball at 1/2, the two independent) and the construction (two cells that partition your
    measure, each with the recording's ratio for heads given the day's waking), heads has 1/3.
  - Section 2.1 (EveryBias.lean): the same proof with a coin of any value h strictly between 0
    and 1. Heads has h/(2 - h), which is less than h. And however the rule divides the value of
    heads between its two wakings, heads has h by the rule.
    Also in the file: from the construction alone, with no use of the tag swap, heads is below h at
    any coin and any urn; the exact value h/(2 - h) at any coin and any urn, by the tag swap; and
    self-sampling with N outsiders at any bias (section 7.3).
  - Section 6 (AlgebraicProof.lean): the algebraic proof with a coin of any value h and an urn of
    any proportion c. Heads has h/(2 - h) at the waking. And the converse: if heads has x at the
    waking, the coin has 2x/(1 + x). The results of the file are listed below.
  - The model in sets of Appendix B: two measures that meet every condition of the proof, so
    the theorem is not empty.
  - Section 5.1: the subdivision lemma; (S1), Sure Thing inside E; (S2), which is (B): in any
    later measure in which E is certain and the cells of E have the ratio for X that they are
    defined with, the unconditional probability of X is the conditional one.

What is in the files and not in the paper as it now stands
  Section 5 of the paper became shorter on 29 Dec 2026. The files keep what was checked for the
  longer section, and say so where it stands: Jeffrey's rule (J) as a measure and its conflict with
  the proved value (section 5.3 of the drafts up to 28 Dec 2026), total probability and (B) for a
  partition of n cells ((S4) and (S5) there), three displays of an earlier appendix, (C1) to (C3),
  and values from footnotes that are no longer in the paper. The step called (S2) now is (S3) in
  those drafts. The source lines given in the comments are lines of those drafts.
  The comments quote the paper as it stood when each file was written. Some of the sentences
  have been reworded since.
  Display numbers in the comments are those of Draft 4. Four numbered displays of Draft 3 are not
  numbered in Draft 4. They are cited as (15 of Draft 3), (16 of Draft 3), (17 of Draft 3) and
  (19 of Draft 3). The case of the train (section 10.1 of Draft 3) is not in Draft 4, and its
  theorems are no longer in Cases.lean.

What the files assume, said plainly
  - Measures are finitely additive, on an algebra of events. In YourProof.lean, Displays.lean
    and Cases.lean they take rational values. The files with any_field in the name state the same
    theorems with values in any ordered field, the real numbers included. There the finite models stay
    over the rationals, and four statements are left out: three about limits (an ordered field
    need not be Archimedean) and one footnote's arithmetic with fixed numbers.
  - In (S2), 'with the same definitions' is written as: the later measure gives X, in each cell
    of E, the ratio the first measure gives it. From that and E certain the value follows.
    YourProof.lean also states it with the definitions as one object (bayes_of_definitions).
    (B) is stated for the same definitions at both times (the paper, section 5.1); Lean checks
    what follows from it.
  - No measure meets the conditions of the main proof and gives heads a value other than 1/3
    (no_other_value).

How to run it
  1. Install Lean 4 (https://lean-lang.org). The files were checked with version 4.36.0.
  2. Run each file by itself:
       lean YourProof.lean
       lean EveryBias.lean
       lean Displays.lean
       lean OneBoxing.lean
       lean Cases.lean
       lean YourProof_any_field.lean
       lean Displays_any_field.lean
       lean EveryBias_any_field.lean
       lean AlgebraicProof.lean
       lean AlgebraicProof_any_field.lean
  Each run should end without any error or warning. It prints, for the results named at the end
  of the file, the axioms they rest on: propext, Classical.choice, Quot.sound, or fewer of
  these, or none. These are the axioms of Lean's standard logic. No library beyond Lean's own is used. The lines each
  run should print are in the files expected_output_*.txt.

How to read it
  Each theorem carries a comment naming the display or the sentence of the paper that it
  states. Lean certifies that each statement follows from the hypotheses written in front of
  it. Whether a statement says what the paper's sentence says is for the reader to check, by
  reading the two side by side.

The letters
  As in the paper: the Greek letter pi is your measure, and Pr is the recording's.

The numbered displays (Displays.lean)
  The paper's other numbered displays, each with the justification the paper gives after it:
  (6) and (7) of section 4; the tag-swapping lemma, (8) to (13), and (14); the measures set
  against the proved one, (15) to (18), and four displays of Draft 3 that Draft 4 does not number;
  the full measure, (19) and (20); (21); Sure Thing for a
  finite partition of n cells; Appendix A, (A1) to (A4). Each
  theorem's comment gives the display's number, the display as it stands in the source, and any
  choice made in stating it.

The tag-swap equation by a second partition (in Displays.lean, not a display of the paper)
  In the lemma, (13) is derived from the equation pi(H | C) = pi(H | not-C). The file also derives
  that equation: with a second pair of cells, being certain that today is the day the ball marks
  and being certain that it is the other day, the ball has the urn's proportion c in each cell;
  Sure Thing gives pi(C) = c; with the lines of (10) that is A = B = 1/3. From it: (14) at every
  urn, pi(H | C) = 1/3, and, with C certain, pi(H) = 1/3; and the second line of (18).

The uneven urn has a model (in Displays.lean)
  For every proportion c strictly between 0 and 1, the recording's measure on the four outcomes
  and your measure on the six points (c/3, c/3, (1-c)/3 on the Monday points; (1-c)/3, c/3,
  (1-c)/3 on the Tuesday points) meet all the conditions of the lemma and of the second
  partition together, and the general theorems are applied to them. At c = 99/100 the values of
  (18) are read off the model.

Numbers given in the text (in Displays.lean)
  - Section 7.3 ((19) of Draft 3): the difference from 1/3 is exactly 2/(3(3N + 4)), and it is below any positive
    number from some N on.
  - After (17): the calculation with an uneven urn, stated with a measure.
  - From footnotes of earlier drafts: a die, 1/6 + 1/6 = 1/3 and 1/6 + 1/4 = 5/12; and, on
    Jeffrey's rule, 0.9 if you are sure of what she said, 0.74 if you are 0.8 sure, and, with the
    same doubt at every level, values that go down toward 1/2.
  - Section 6.1, the gas stations: the manifesto's measure as a finite model (the coin and the
    three urns, sixteen points). Heads has 1/3 at a meeting at either station. With any
    proportion in the where urn, heads has 1/3 given a meeting. With one station's balls only
    in the where urn, two thirds of the meetings are at that station, with heads at 1/2 there
    and 0 at the other. With a 'meet' ball drawn with chance s, heads has s/(1 + s) at a meeting,
    at either station, which is 1/2 at s = 1.

Section 4.1 (OneBoxing.lean)
  What is stated and accepted:
  - Two boxes is a thousand more whatever the opaque box holds.
  - The punishing predictor: the opaque box holds the million iff your choice is not what the rule
    recommends. Then, whatever is recommended, acting against it gets more than acting on it.
    A rule that takes the arrangement into account goes from one box to two and from two to
    one: it has no recommendation it can keep.
  - The two-boxer's rule compares the acts with the box as it is. Whatever was recommended and
    whatever the box holds, it gives two boxes, so it keeps its recommendation.
  - Gideon's paradox: if the prize is won exactly by an irrational choice, and a choice that
    wins is thereby not irrational, the prize is not won.
  - The mixture of the two rules: whatever the
    weight on the one-boxing rule, the mixture says two boxes exactly when the weight times the
    prize is at most the thousand, that is, when the weight is at most a thousand over the
    prize. With the full weight kept, the recommendation is never the one it was a step before.
    With the weight halved again and again, as the example, the act settles after one halving
    at two thousand, two at four thousand, ten at a million (for any weight to start from above
    0.512 and at most 1); at every prize it settles and stays settled; for every number of
    halvings there is a prize at which it has not settled, and a prize at which it settles only
    later, so the weight at which it settles goes to 0.
  - With the opaque box empty, every chance of taking one box is a loss, and the one chance
    that loses nothing is 0.
  What is not stated, because it is not a calculation: that anyone who gives a reason to
  one-box follows a rule that takes the arrangement into account, and that the punishing
  predictor can act on any rule whatever, a coin included. These are argued in the paper, section 4.1.

The cases (Cases.lean)
  Where the paper describes a case with chances, the case is built as a finite model, a list of
  points with weights, and the paper's values are derived on it. Each theorem quotes the
  sentence it states and names every choice made in stating it.
  - Sections 1 and 2 on the model of Appendix B, and (B2) as sets.
  - Section 3: the two guesses; Jack and Jill, with your measure in each cell equal to the
    recording's conditional for every event of the experiment; Gilad's room and box, at the
    even urn and at any urn.
  - Section 4: the worth of the ticket to each side at any price, and EDT's price per run.
  - Section 5: the peanut butter (an event independent of the ratio splits E into two cells
    with the same ratio); the die; Amina's recording at 0.9. From the drafts up to 28 Dec 2026: (J)
    at u = 0; two items taken in opposite orders, where (J) can give two values and conditioning
    gives one; the noisy signal and the reliable device; Amina's case under (J).
  - Section 6.1: the gas stations with every urn as a parameter: the owner who moves the where
    urn, the altruist, both urns his and the eighth of all the customers, the whether urn, and
    the second before you pull in.
  - Section 7: Sleeping Beauty on Sunday at any urn; the halfer measure on the six points ((15) of Draft 3); the
    measure with the four quarters; double halfing; outsiders in the reference class; the
    Doomsday factor and its limit; the bets of section 7.4; the Monday clock-time prior.
  - Section 8: the pairs of runs at any bias; which pair is the coin; a rule's cell
    probabilities at an uneven urn; the Wednesday case at every urn, and the 3/7 that a
    self-sampling rule gives there; the arithmetic of the ur-prior rules; the reference-class
    case; the lemma's cells at every urn.
  - Section 9: tag-swapped driving (1/4, 1/8, the prize at 1/3 given either sign); Monday balls
    only and the driver's coin, 1/(1+p); the payoffs at the intersection and of a coin chosen in
    advance, for the paper's payoffs and for any payoffs; the division that gives the first
    intersection (2-p)/2; the urn on the clock-times; the planner's two events.
  Not stated: two footnotes that appeal to the law of large numbers, a sum over infinitely many
  cells (the measures here are finitely additive), and sentences that are arguments and not
  calculations.

The algebraic proof (AlgebraicProof.lean)
  Section 6, the algebraic proof, part 2 (any coin h, 0 < h < 1, and any urn c):
  - lines_h: the justification of (11'): each outcome of [M] has under a its value in Pr
    multiplied by A', and each outcome of [T] under b multiplied by B'
  - display11p_C: (11'), pi(H | C), wherever the urn has a Monday ball (c = 1 included)
  - display11p_nC: (11'), pi(H | not-C), wherever the urn has a Tuesday ball (c = 0 included)
  - display12p_iff: the two conditionals of (11') are equal iff A' = B'
  - display12p: (12'): with the swap, pi(H | C) = pi(H | not-C) = pi(H) = h/(2 - h) < Pr(H). Items
    2 and 3 of the statement of the algebraic proof
  - part1_is_a_case: item 1 and (13): at the fair coin each is 1/3, and pi(a) = (1 + c)/3
  - from_AB: with A' = B', at any urn, the ends included: pi(H) = h/(2 - h), and pi(a) =
    Pr([M])/(2 - h)
  - end_monday_only: c = 1: pi(C) = 1, pi(not-C) = 0, pi(H) = pi(H | C)
  - end_tuesday_only: c = 0: the same with the tags swapped
  - display_after_13: (1+c)/3 . c/(1+c) + (2-c)/3 . (1-c)/(2-c) = c/3 + (1-c)/3 = 1/3
  The algebraic converse:
  - algebraic_converse: if pi(H) = x, then Pr(H) = 2x/(1 + x), and 0 < x < 1
  - converse_back: every x strictly between 0 and 1 has its coin, 2x/(1 + x), which is strictly
    between 0 and 1, gives the answer x, and is greater than x
  - two_answers_two_coins: two answers are correct only with two coins
  Section 6, the paragraph after (12'): the swap by Sure Thing, at any coin:
  - algebraic_proof_by_second_partition: with a second pair of cells (certain that today is the
    day the ball marks, certain that it is the other day) Sure Thing gives pi(C) = c, and with the
    lines of (11') that is A' = B'. So (12') and the converse follow with no further hypothesis.
    Displays.lean has this at the fair coin; here it is at any coin. The paper's last step (each
    denominator of (11') is 1) is the same equation: pi(C) is c times the first denominator.
  Footnote 6 (section 1.3):
  - footnote6: given a, [M] has 1; given b, [T] has 1; a-and-b has 0; [M]-and-[T] is not-H; pi([T]
    | a) = pi(not-H | a) and pi([M] | b) = pi(not-H | b), at any coin and urn
  - footnote6_fair: both are 2/3 with the fair coin and the fair urn
  - footnote6_tails: not-H has 1 - h/(2 - h), strictly between 0 and 1
  Section 4, at any value g of heads:
  - fair_price: the ticket is worth g - x to the buyer, and the fair price is g
  - edt_price_any: EDT's price is g/(2 - g), below g, and it is the fair price only for another
    value of heads
  - whole_experiment: at 1/5 the buyer gains 4/5 on heads and loses 2/5 on tails, 1/5 on average;
    at 1/3 neither side gains; with a coin of any value h the price at which neither side gains
    over the whole experiment is h/(2 - h)
  - edt_any_coin: EDT's price with the proved value is h/(4 - 3h), and there the buyer gains 2h(1
    - h)/(4 - 3h) on average over the whole experiment, at any coin
  Sections 7.1 to 7.3 and 8.1:
  - halfers_any_bias: h/(2 - h) differs from h at every coin; a half at the waking is correct only
    with a coin at 2/3
  - proportions_kept_iff: a rule that divides each outcome by the number of its members keeps the
    proportion between two outcomes iff the two numbers are equal
  - rule_by_members: with nH members on heads and nT on tails the rule gives heads h . nT to 2 .
    (1 - h) . nH: the proved proportion iff nH = nT, and h to 1 - h with one on heads and two on
    tails
  - outsiders_wakings: 2 . (N+1)/(N+2) is below 2 at every N; 1, 4/3, 3/2 at N = 0, 1, 2
  - outsiders_other_coin: with one outsider and the fair coin the rule gives 3/7, which is correct
    with a coin at 3/5; the average of 3/5 and 1/2 is 11/20 (used in an earlier form of section
    8.1)
  - step1_pairs: b . (1 - b) = (1 - b) . b, and given that the trials of a pair differ each order
    has 1/2, at any b strictly between 0 and 1

What AlgebraicProof.lean assumes, said plainly
  - As in the other files: measures are finitely additive on an algebra of events; the
    construction pi(X | a) = Pr(X | [M]), pi(X | b) = Pr(X | [T]) is assumed at the four outcomes
    X; a and b are exclusive and exhaustive as sets; 0 < pi(a) < 1.
  - Independence is written as in section 1.2 of Draft 4: Pr(H and C) = Pr(H) . Pr(C).
  - In display12p, "by the swap they are equal" is the hypothesis pi(H | C) = pi(H | not-C).
    algebraic_proof_by_second_partition derives that equation.
  - At the two ends of the urn one of the two conditionals has no value, so the swap equation
    cannot be stated there. A' = B' is carried to the ends as a hypothesis, as the paper does
    ("the values given C are those of the case with Monday balls only").
  - That the conditions can be met together, at every coin and every urn with balls of both
    kinds, is model_any_bias in EveryBias.lean (the six points with their weights).
  - Two negative tests were run on 1 Jan 2027: with h in place of h/(2 - h) in display12p, and
    with x in place of 2x/(1 + x) in algebraic_converse, Lean refuses the file.

Not stated in AlgebraicProof.lean, because they are not calculations
  The sentences of Draft 4 on the one measure at the Archimedean point (section 1.3), on working
  back to Sunday and forward again (section 7.1), and the report of Schwarz (2025).
