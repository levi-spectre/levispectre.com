/-
  Lean 4 check for the paper "Unboxing one-boxing: a probabilistic adequacy criterion" (Levi Spectre, December 2026): the
  prices of section 6 with Lemmas 1 and 2, the bets of section 6.4, the price of section 7.2 when
  the act is a clue by a difference `d`, the statements of section 7.3 (the test for artificial
  agents), the algebra of section A of the Appendix at any bias `h` of the coin and any
  proportion `c` of the urn, and the numbers of its section D.

  Stand-alone, Lean 4.36.0, nothing beyond Lean's own library:  lean PricesAndAppendix.lean
  Everything is over the rationals. The measures themselves (the six points, `pi`, `Pr`) are in
  Unboxing.lean and NoUpdate.lean; here are the calculations made on their values.
-/

set_option linter.unusedVariables false

namespace PricesAndAppendix

/-! ## Section 6 and section 6.1: the two prices -/

/-- The evidential calculation of buying the ticket at price `x`, with `g` for heads given the
    act: `g (1 - x) - (1 - g) 2 x`  (display (7)). -/
def edtBuy (g x : Rat) : Rat := g * (1 - x) - (1 - g) * (2 * x)

/-- The value of buying at price `x` in a measure that gives heads `p`: `p (1 - x) - (1 - p) x`. -/
def buy (p x : Rat) : Rat := p * (1 - x) - (1 - p) * x

/-- What the selling side has is what the buying side pays. -/
def sell (p x : Rat) : Rat := - buy p x

/-- No utility function enters: the buying side is worth `p - x` and the selling side `x - p`,
    and both are 0 exactly at `x = p`. -/
theorem fair_price (p x : Rat) :
    buy p x = p - x ∧ sell p x = x - p ∧ ((buy p x = 0 ∧ sell p x = 0) ↔ x = p) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [buy, sell] <;> grind

/-- "A fair price is one at which you are indifferent as to which side Jill takes": the two
    sides are worth the same exactly at `x = p`. -/
theorem indifferent_iff (p x : Rat) : buy p x = sell p x ↔ x = p := by
  simp [buy, sell]; grind

/-- With the proved value `1/3`, the evidential calculation is 0 exactly at the price `1/5`. -/
theorem edt_price (x : Rat) : edtBuy (1/3) x = 0 ↔ x = 1/5 := by
  simp [edtBuy]; grind

/-- "At 1/5 the ticket is worth 1/3 - 1/5 = 2/15 to the side that buys it and -2/15 to the side
    that sells it", so at 1/5 you are not indifferent as to which side Jill takes. -/
theorem at_a_fifth : buy (1/3) (1/5) = 2/15 ∧ sell (1/3) (1/5) = -2/15 ∧
    buy (1/3) (1/5) ≠ sell (1/3) (1/5) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [buy, sell] <;> grind

/-- Jill as an evidential decision theorist, at the price `1/3`: her theory gives selling `2/9`
    (buying `-2/9`); in `pi` either side is 0. -/
theorem jill_at_a_third : edtBuy (1/3) (1/3) = -2/9 ∧ - edtBuy (1/3) (1/3) = 2/9 ∧
    buy (1/3) (1/3) = 0 ∧ sell (1/3) (1/3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [edtBuy, buy, sell] <;> grind

/-- "At 1/5 her theory leaves her indifferent, and you are not." -/
theorem jill_at_a_fifth : edtBuy (1/3) (1/5) = 0 ∧ - edtBuy (1/3) (1/5) = 0 ∧
    buy (1/3) (1/5) ≠ sell (1/3) (1/5) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [edtBuy, buy, sell] <;> grind

/-- "Your price, 1/3, can be given by evidential decision theory only in a measure with
    pi(H) = 1/2": the evidential calculation is 0 at the price `1/3` exactly when `g = 1/2`. -/
theorem third_only_with_a_half (g : Rat) : edtBuy g (1/3) = 0 ↔ g = 1/2 := by
  simp [edtBuy]; grind

/-! ## Section 6.4: the improved bet -/

/-- The original bet, for one who says "deal" now: on heads -9; on tails 6 if "deal" is said at
    the other waking too, and nothing if it is not. -/
def original (heads dealAtOther : Bool) : Int :=
  if heads then -9 else if dealAtOther then 6 else 0

/-- The improved bet, for one who says "deal" now: on heads -9; on tails 3 for this waking, and
    3 more for the other if "deal" is said there. -/
def improved (heads dealAtOther : Bool) : Int :=
  if heads then -9 else if dealAtOther then 6 else 3

/-- "it dominates the original, since it pays at least as much however the coin
    lands and whatever you say at the other waking", and in one case it pays more. -/
theorem improved_dominates :
    (∀ heads dealAtOther, original heads dealAtOther ≤ improved heads dealAtOther) ∧
    original false false < improved false false := by decide

/-- "(1/3)(-9) + (1/3)(3) + (1/3)(3) = -1". -/
theorem improved_value : (1/3 : Rat) * (-9) + (1/3) * 3 + (1/3) * 3 = -1 := by grind

/-- "The single 6 multiplied by tails' 2/3 gives 4. As 3 for each of the two wakings, each with
    its own 1/3, it gives 2." With heads' -9 the first is the book's +1. -/
theorem six_once_three_twice :
    (2/3 : Rat) * 6 = 4 ∧ (1/3 : Rat) * 3 + (1/3) * 3 = 2 ∧
    (1/3 : Rat) * (-9) + (2/3) * 6 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The 6 divided between the two tails wakings in any way, 2 and 4 included: the value is -1. -/
theorem any_division (x : Rat) : (1/3 : Rat) * (-9) + (1/3) * x + (1/3) * (6 - x) = -1 := by grind

/-- "a single payment multiplied by it is counted twice", for any payment `a`. -/
theorem counted_twice (a : Rat) :
    (2/3 : Rat) * a = 2 * ((1/3) * (a/2) + (1/3) * (a/2)) := by grind

/-! ## Section 7.2: the act as a clue by a difference `d` -/

/-- The calculation of buying at price `x` when, given the decision, buying now raises the
    probability that you buy at the other waking by `d`: `g (1 - x) - (1 - g) (1 + d) x`. -/
def clueBuy (g d x : Rat) : Rat := g * (1 - x) - (1 - g) * ((1 + d) * x)

/-- At `d = 0` it is the value of buying in the measure, and at `d = 1` it is display (7). -/
theorem clue_ends (g x : Rat) : clueBuy g 0 x = buy g x ∧ clueBuy g 1 x = edtBuy g x := by
  refine ⟨?_, ?_⟩ <;> simp [clueBuy, buy, edtBuy] <;> grind

/-- With the proved value `1/3`, the calculation is 0 exactly at the price `x` with
    `x (3 + 2 d) = 1`, that is, `x = 1/(3 + 2 d)`. -/
theorem clue_price (d x : Rat) : clueBuy (1/3) d x = 0 ↔ x * (3 + 2 * d) = 1 := by
  simp [clueBuy]; grind

/-- That price is the proved price `1/3` only at `d = 0`, and it is `1/5` at `d = 1`. -/
theorem clue_price_values (d : Rat) :
    ((1/3 : Rat) * (3 + 2 * d) = 1 ↔ d = 0) ∧ (1/5 : Rat) * (3 + 2 * 1) = 1 := by
  refine ⟨?_, ?_⟩ <;> grind

/-! ## Lemmas 1 and 2 (sections 6.1 and 6.2) and section 7.2: any `p`, any `d` -/

/-- With any value `p` for heads, the evidential calculation is 0 exactly at the price `x` with
    `x (2 - p) = p`, that is, `x = p/(2 - p)`. -/
theorem edt_price_any (p x : Rat) : edtBuy p x = 0 ↔ x * (2 - p) = p := by
  simp [edtBuy]; grind

theorem pos_of_mul_pos (a b : Rat) (hb : 0 < b) (hab : 0 < a * b) : 0 < a := by
  by_cases h : 0 < a
  · exact h
  · by_cases z : a = 0
    · subst z; simp at hab
    · have na : 0 < -a := by grind
      have := Rat.mul_pos na hb
      grind

/-- Lemma 1, first part: for `0 < p < 1` that price is below `p`. -/
theorem lemma_one_below (p x : Rat) (p0 : 0 < p) (p1 : p < 1) (e : x * (2 - p) = p) : x < p := by
  have k : (p - x) * (2 - p) = p * (1 - p) := by grind
  have pos : 0 < p * (1 - p) := Rat.mul_pos p0 (by grind)
  have := pos_of_mul_pos (p - x) (2 - p) (by grind) (by rw [k]; exact pos)
  grind

/-- Lemma 1, second part: the evidential calculation is 0 at the price `p` exactly with a value
    `g` for heads such that `g (1 + p) = 2 p`, that is, `g = 2 p/(1 + p)`. -/
theorem lemma_one_needs (g p : Rat) : edtBuy g p = 0 ↔ g * (1 + p) = 2 * p := by
  simp [edtBuy]; grind

/-- Lemma 1, third part: for `0 < p < 1` that value is above `p`. -/
theorem lemma_one_above (p g : Rat) (p0 : 0 < p) (p1 : p < 1) (e : g * (1 + p) = 2 * p) :
    p < g := by
  have k : (g - p) * (1 + p) = p * (1 - p) := by grind
  have pos : 0 < p * (1 - p) := Rat.mul_pos p0 (by grind)
  have := pos_of_mul_pos (g - p) (1 + p) (by grind) (by rw [k]; exact pos)
  grind

/-- Where `p` comes from a coin of bias `h`, `p = h/(2 - h)`, the value needed is `h`: the value
    where tails too has one waking. -/
theorem one_waking (h p g : Rat) (h0 : 0 < h) (h1 : h < 1) (hp : p * (2 - h) = h) :
    g * (1 + p) = 2 * p ↔ g = h := by
  constructor
  · intro e
    have k : (g - h) * 2 = 0 := by
      have e2 : g * (1 + p) * (2 - h) = 2 * p * (2 - h) := by rw [e]
      grind
    grind
  · intro e; subst e
    have d : (2 : Rat) - g ≠ 0 := by grind
    grind

/-- Section 7.2: with any value `p` for heads and the act a clue by a difference `d`, the
    calculation is 0 exactly at the price `x` with `x (1 + d (1 - p)) = p`. -/
theorem clue_price_any (p d x : Rat) : clueBuy p d x = 0 ↔ x * (1 + d * (1 - p)) = p := by
  simp [clueBuy]; grind

/-- For `0 < p < 1` that price is `p` only at `d = 0`. -/
theorem clue_fair_only_at_zero (p d : Rat) (p0 : 0 < p) (p1 : p < 1) :
    p * (1 + d * (1 - p)) = p ↔ d = 0 := by
  constructor
  · intro e
    have k : d * (p * (1 - p)) = 0 := by grind
    have pos : 0 < p * (1 - p) := Rat.mul_pos p0 (by grind)
    rcases Rat.mul_eq_zero.mp k with z | z
    · exact z
    · grind
  · intro e; subst e; grind

/-- The value `g` with which the calculation is 0 at the price `p`: `g (1 + d p) = p (1 + d)`. -/
theorem clue_needs (g d p : Rat) : clueBuy g d p = 0 ↔ g * (1 + d * p) = p * (1 + d) := by
  simp [clueBuy]; grind

/-- With `p = h/(2 - h)`, that value is the value of a case with `k = 2/(1 + d)` wakings on
    tails, `h/(h + k (1 - h))`: one waking at `d = 1`, and two, the case itself, at `d = 0`. -/
theorem wakings (h p d k g : Rat) (h0 : 0 < h) (h1 : h < 1) (d0 : 0 < 1 + d)
    (hp : p * (2 - h) = h) (hk : k * (1 + d) = 2) :
    g * (1 + d * p) = p * (1 + d) ↔ g * (h + k * (1 - h)) = h := by
  constructor
  · intro e
    have e2 : g * (1 + d * p) * (2 - h) * k = p * (1 + d) * (2 - h) * k := by rw [e]
    grind
  · intro e
    have e2 : g * (h + k * (1 - h)) * (1 + d) = h * (1 + d) := by rw [e]
    have d2 : (2 : Rat) - h ≠ 0 := by grind
    grind

/-- Section 6.1, the average over runs: at 1/5 the buyer at every waking gains four fifths on the
    heads ticket and loses two fifths on the two tails tickets, which is 1/5 per run. -/
theorem a_fifth_over_runs :
    (1/2 : Rat) * (1 - 1/5) + (1/2) * (2 * (-(1/5))) = 1/5 := by grind

/-- Section 6.2: with heads at a half at the waking the calculation is 0 at the price 1/3, and it
    is 0 at the price 1/2 only with heads at 2/3. -/
theorem a_half_at_the_waking (g x : Rat) :
    (edtBuy (1/2) x = 0 ↔ x = 1/3) ∧ (edtBuy g (1/2) = 0 ↔ g = 2/3) := by
  constructor <;> simp [edtBuy] <;> grind

/-- Lemma 2 (Proportionality) as a ratio: heads is to tails as `h` is to `2 (1 - h)` exactly when
    heads is `h/(2 - h)`, the value that `tag_swapping_lemma` below gives at every `c`. -/
theorem proportion_iff (p h : Rat) (h1 : h < 1) :
    p * (2 * (1 - h)) = (1 - p) * h ↔ p = h / (2 - h) := by
  have d : 2 - h ≠ 0 := by grind
  have k0 : h = (h / (2 - h)) * (2 - h) := by grind
  constructor
  · intro e
    have k : (p - h / (2 - h)) * (2 - h) = 0 := by grind
    rcases Rat.mul_eq_zero.mp k with z | z
    · grind
    · exact absurd z d
  · intro e
    have e2 : p * (2 - h) = h := by rw [e]; grind
    grind

/-- With an even urn the value can be read off the two cells: each gives heads `h/(2 - h)`. -/
theorem even_urn_cells (h : Rat) (h1 : h < 1) :
    h * (1/2) / (h * (1/2) + 1 - h) = h / (2 - h) ∧
    h * (1 - 1/2) / (h * (1 - 1/2) + 1 - h) = h / (2 - h) := by
  have d : 2 - h ≠ 0 := by grind
  have d1 : h * (1/2) + 1 - h ≠ 0 := by grind
  have d2 : h * (1 - 1/2) + 1 - h ≠ 0 := by grind
  refine ⟨?_, ?_⟩ <;> grind

/-- The evidential price doubles tails again: at that price `x` is to `1 - x` as `p` is to
    `2 (1 - p)`. -/
theorem price_doubles_tails (p x : Rat) : edtBuy p x = 0 ↔ x * (2 * (1 - p)) = p * (1 - x) := by
  simp [edtBuy]; grind

/-- Section 7.2: at `d = -1` the price is 1 whatever positive value heads has. -/
theorem clue_minus_one (p x : Rat) (p0 : 0 < p) : clueBuy p (-1) x = 0 ↔ x = 1 := by
  constructor
  · intro e
    have k : p * (1 - x) = 0 := by simp [clueBuy] at e; grind
    rcases Rat.mul_eq_zero.mp k with z | z <;> grind
  · intro e; subst e; simp [clueBuy]; grind

/-! ## Section 7.3: the test for artificial agents -/

/-- Over runs, with the coin at a half: a ticket on heads bought at every waking at a third
    gains two thirds at the one waking on heads and loses a third at each of the two wakings
    on tails, which comes to 0. -/
theorem breaks_even_over_runs :
    (1/2 : Rat) * (1 - 1/3) + (1/2) * (2 * (-(1/3))) = 0 := by
  grind

/-- Of all the wakings a third are on heads: a run has one waking on heads, at a half, and two
    on tails, at a half; if `f` of the wakings over runs are the wakings on heads, `f` is a
    third. -/
theorem a_third_of_the_wakings (f : Rat) (e : f * ((1/2) * 1 + (1/2) * 2) = (1/2) * 1) :
    f = 1/3 := by
  grind

/-- The exact offset, for heads and tails. `pH` and `pT` are the proved values, `mH` and `mT`
    those of another measure, neither of them 0, and `uH`, `uT` the utility of an act in each
    state. With the utility in each state multiplied by the state's proved value over its new
    one, the act has in the new measure the value it had. -/
theorem exact_offset (pH pT mH mT uH uT : Rat) (hH : mH ≠ 0) (hT : mT ≠ 0) :
    mH * ((pH / mH) * uH) + mT * ((pT / mT) * uT) = pH * uH + pT * uT := by
  grind

/-- The same for one state. -/
theorem offset_in_a_state (p m u : Rat) (h : m ≠ 0) : m * ((p / m) * u) = p * u := by
  grind

/-- The exact offset with any finite number of states. Each state is a triple: its proved
    value, its value in the other measure (not 0), and the utility of the act in it. -/
theorem exact_offset_any (l : List (Rat × Rat × Rat)) (h : ∀ s ∈ l, s.2.1 ≠ 0) :
    (l.map (fun s => s.2.1 * ((s.1 / s.2.1) * s.2.2))).sum
      = (l.map (fun s => s.1 * s.2.2)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : a.2.1 ≠ 0 := h a (List.mem_cons_self ..)
    have ht : ∀ s ∈ t, s.2.1 ≠ 0 := fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp [List.map_cons, List.sum_cons, ih ht, offset_in_a_state a.1 a.2.1 a.2.2 ha]

/-- "up to amounts added in each state that cancel across the states in the new measure": an act
    has the value it had exactly when what the new utilities add to the proportional ones cancels
    in the new measure. -/
theorem offset_iff_cancelling (pH pT mH mT uH uT vH vT : Rat) (hH : mH ≠ 0) (hT : mT ≠ 0) :
    mH * vH + mT * vT = pH * uH + pT * uT ↔
    mH * (vH - (pH / mH) * uH) + mT * (vT - (pT / mT) * uT) = 0 := by
  constructor <;> intro e <;> grind

/-- A change of case: with one waking on tails the fair price is a half, and the calculation
    that still counts tails twice, (7) with heads at a half, is 0 exactly at a third. -/
theorem counted_twice_names_a_third (x : Rat) :
    (buy (1/2) x = 0 ↔ x = 1/2) ∧ (edtBuy (1/2) x = 0 ↔ x = 1/3) := by
  constructor <;> simp [buy, edtBuy] <;> grind

/-! ## Appendix, section A: the even urn, where the swap is not needed -/

/-- Even urn, a coin of any bias: heads is `h/(2 - h)` whatever value `q` your cell `a` has. -/
theorem even_urn_any_coin (h q : Rat) (h1 : h < 1) :
    q * (h * (1/2) / (h * (1/2) + 1 - h)) + (1 - q) * (h * (1 - 1/2) / (h * (1 - 1/2) + 1 - h)) = h / (2 - h) := by
  have d : 2 - h ≠ 0 := by grind
  have d1 : h * (1/2) + 1 - h ≠ 0 := by grind
  have d2 : h * (1 - 1/2) + 1 - h ≠ 0 := by grind
  have e1 : h * (1/2) / (h * (1/2) + 1 - h) = h / (2 - h) := by grind
  have e2 : h * (1 - 1/2) / (h * (1 - 1/2) + 1 - h) = h / (2 - h) := by grind
  rw [e1, e2]; grind

/-! ## Appendix, section A: the tag-swapping lemma, any bias `h` and any urn `c` -/

/-- The tag-swapping lemma, at any bias `h` of the coin and any distribution `c` of the urn. `s` and `t` are the common factors of your two cells: by the
    construction each cell keeps the recording's proportions. The swap: the odds of the Monday to
    the Tuesday waking, given tails and a Monday ball, are the odds of the Tuesday to the Monday
    waking, given tails and a Tuesday ball (here as equal products of the four values). Then
    `s = t = 1/(2 - h)`, and heads is `h/(2 - h)`, whatever `c` is. No measure that meets the
    conditions gives heads another value. -/
theorem tag_swapping_lemma (h c s t : Rat) (h1 : h < 1) (c0 : 0 < c) (c1 : c < 1) (s0 : 0 < s) (t0 : 0 < t)
    (swap : ((1-h)*c*s) * ((1-h)*(1-c)*s) = ((1-h)*c*t) * ((1-h)*(1-c)*t))
    (total : h*c*s + (1-h)*c*s + (1-h)*(1-c)*s + h*(1-c)*t + (1-h)*c*t + (1-h)*(1-c)*t = 1) :
    s = t ∧ s * (2 - h) = 1 ∧ (h*c*s + h*(1-c)*t) * (2 - h) = h := by
  have k1 : (1-h) ≠ 0 := by grind
  have k2 : c ≠ 0 := by grind
  have k3 : (1-c) ≠ 0 := by grind
  have f : (1-h) * ((1-h) * (c * ((1-c) * ((s - t) * (s + t))))) = 0 := by grind
  have st : s = t := by
    rcases Rat.mul_eq_zero.mp f with z | z
    · exact absurd z k1
    rcases Rat.mul_eq_zero.mp z with z | z
    · exact absurd z k1
    rcases Rat.mul_eq_zero.mp z with z | z
    · exact absurd z k2
    rcases Rat.mul_eq_zero.mp z with z | z
    · exact absurd z k3
    rcases Rat.mul_eq_zero.mp z with z | z <;> grind
  subst st
  have u : s * (2 - h) = 1 := by grind
  refine ⟨rfl, u, ?_⟩
  have v : (h*c*s + h*(1-c)*s) * (2 - h) = h * (s * (2 - h)) := by grind
  rw [v, u]; grind

/-- What the urn does change: your cell `a` has `(h c + 1 - h)/(2 - h)`, which is `(1 + c)/3` with
    the fair coin. Two urns that differ give it two values, and it is a half at the even urn only. -/
theorem the_urn_redistributes (h c d : Rat) (h0 : 0 < h) (h1 : h < 1) :
    h*c*(1/(2-h)) + (1-h)*c*(1/(2-h)) + (1-h)*(1-c)*(1/(2-h)) = (h*c + 1 - h)/(2-h) ∧
    ((1/2 : Rat)*c + 1 - 1/2)/(2 - 1/2) = (1 + c)/3 ∧
    ((1 + c)/3 = (1 + d)/3 ↔ c = d) ∧ ((h*c + 1 - h) = (2 - h) * (1/2) ↔ c = 1/2) := by
  have k : 2 - h ≠ 0 := by grind
  refine ⟨by grind, by grind, by constructor <;> intro e <;> grind, ?_⟩
  constructor
  · intro e
    have z : h * (c - 1/2) = 0 := by grind
    rcases Rat.mul_eq_zero.mp z with z | z <;> grind
  · intro e; subst e; grind

/-- Given a Monday ball `c` is gone: heads has `h/(2 - h)` and the Monday waking `1/(2 - h)`. -/
theorem given_the_ball (h c : Rat) (h1 : h < 1) (c0 : 0 < c) :
    h*c*(1/(2-h)) + (1-h)*c*(1/(2-h)) + (1-h)*c*(1/(2-h)) = c ∧
    h*c*(1/(2-h)) / c = h/(2-h) ∧ (h*c*(1/(2-h)) + (1-h)*c*(1/(2-h))) / c = 1/(2-h) := by
  have k : 2 - h ≠ 0 := by grind
  have kc : c ≠ 0 := by grind
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The urn with Monday balls only, `c = 1` (the pattern of Sleeping Beauty): three possibilities
    are left, heads on Monday, tails on Monday and tails on Tuesday, with the values they have
    given a Monday ball at any other urn. They sum to 1, heads is `h/(2 - h)`, heads given `a` is
    `h`, and with the fair coin these are 1/3, and 2/3 for `a`. With Tuesday balls only, `c = 0`,
    the same three values stand with `a` and `b` exchanged. -/
theorem one_kind_of_ball (h : Rat) (h1 : h < 1) :
    h*(1/(2-h)) + (1-h)*(1/(2-h)) + (1-h)*(1/(2-h)) = 1 ∧ h*(1/(2-h)) = h/(2-h) ∧
    h*(1/(2-h)) / (h*(1/(2-h)) + (1-h)*(1/(2-h))) = h ∧
    (1/2 : Rat)/(2 - 1/2) = 1/3 ∧ 1/(2 - (1/2 : Rat)) = 2/3 := by
  have k : 2 - h ≠ 0 := by grind
  have e : h*(1/(2-h)) + (1-h)*(1/(2-h)) = 1/(2-h) := by grind
  refine ⟨by grind, by grind, ?_, by grind, by grind⟩
  rw [e]; grind

/-- Three Monday balls and one Tuesday ball, fair coin. The four outcomes have 3/8, 1/8, 3/8 and 1/8
    in `Pr`, and at the waking 1/4 (one waking), 1/12 (one), 1/4 at each of two and 1/12 at each of
    two. They sum to 1, heads is 1/3 and your cell `a` has 7/12. -/
theorem three_to_one : (3/8 : Rat) / (3/2) = 1/4 ∧ (1/8 : Rat) / (3/2) = 1/12 ∧
    (1/4 : Rat) + 1/12 + 2 * (1/4) + 2 * (1/12) = 1 ∧ (1/4 : Rat) + 1/12 = 1/3 ∧
    (1/4 : Rat) + 1/4 + 1/12 = 7/12 ∧ (1 + 3/4 : Rat) / 3 = 7/12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Display (12): the four combined events with any values in `Pr`, the coin fair. With one waking
    for each of the two with heads and two for each of the two with tails, heads is 1/3. -/
theorem the_four_events (e1 e2 e3 e4 : Rat) (heads : e1 + e2 = 1/2) (tails : e3 + e4 = 1/2) :
    (e1 + e2) / (e1 + e2 + 2 * (e3 + e4)) = 1/3 := by
  rw [heads, tails]; grind

/-! ## Appendix, section B: before the swap, and the two steps in general -/

/-- Without the swap: from the construction alone, with both cells possible (`s`, `t` positive), heads
    is below the coin's own bias `h`, at any coin and any urn. `x` is the total of the two heads
    possibilities and `y` of the four with tails. -/
theorem heads_below_the_coin (h c s t : Rat) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 < c) (c1 : c < 1)
    (s0 : 0 < s) (t0 : 0 < t)
    (total : h*c*s + (1-h)*c*s + (1-h)*(1-c)*s + h*(1-c)*t + (1-h)*c*t + (1-h)*(1-c)*t = 1) :
    h*c*s + h*(1-c)*t < h := by
  have a : 0 < (1-c)*s := Rat.mul_pos (by grind) s0
  have b : 0 < c*t := Rat.mul_pos c0 t0
  have e : 0 < h*((1-h)*((1-c)*s + c*t)) := Rat.mul_pos h0 (Rat.mul_pos (by grind) (by grind))
  have k : h*1 - (h*c*s + h*(1-c)*t) = h*((1-h)*((1-c)*s + c*t)) := by
    rw [← total]; grind
  grind

/-- An outcome with probability `p` and `k` wakings, the others together with `r` (the sum of
    probability times wakings). Its value `p k/(p k + r)` is `p` exactly when `r = k (1 - p)`,
    that is, when the others have `k` wakings on average. -/
theorem an_import_is_right_only_at_equal_wakings (p k r : Rat) (p0 : 0 < p) (k0 : 0 < k) (r0 : 0 < r) :
    p*k / (p*k + r) = p ↔ r = k*(1-p) := by
  have pk : 0 < p*k := Rat.mul_pos p0 k0
  have d : p*k + r ≠ 0 := by grind
  constructor
  · intro e
    have e2 : p*k = p*(p*k + r) := by
      have := Rat.div_mul_cancel (a := p*k) d; rw [e] at this; grind
    have z : p*(k - (p*k + r)) = 0 := by grind
    rcases Rat.mul_eq_zero.mp z with z | z <;> grind
  · intro e; subst e; grind

/-- The fair price is the probability: neither side of a bet that pays 1 has an expected gain. -/
theorem one_fair_price (q x : Rat) : q*(1-x) + (1-q)*(0-x) = 0 ↔ x = q := by
  constructor <;> intro e <;> grind

/-- The totals of the two cells are positive. -/
theorem denominators (h c : Rat) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 < c) (c1 : c < 1) :
    0 < h * c + 1 - h ∧ 0 < h * (1 - c) + 1 - h ∧ 0 < 2 - h := by
  have a : 0 < h * c := Rat.mul_pos h0 c0
  have b : 0 < h * (1 - c) := Rat.mul_pos h0 (by grind)
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The fair coin: `h/(2 - h)` is `1/3`, `q` is `(1 + c)/3`; the fair urn: `q = 1/2` at every `h`. -/
theorem fair_coin_fair_urn (h c : Rat) (h1 : h < 1) :
    (1/2 : Rat) / (2 - 1/2) = 1/3 ∧
    ((1/2 : Rat) * c + 1 - 1/2) / (2 - 1/2) = (1 + c) / 3 ∧
    (h * (1/2) + 1 - h) / (2 - h) = 1/2 := by
  have d : 2 - h ≠ 0 := by grind
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- "heads is to tails as h is to 2 (1 - h)": `h/(2 - h)` and `2 (1 - h)/(2 - h)` sum to 1; and
    `h/(2 - h)` is the coin's own bias `h` only at `h = 0` or `h = 1`, so it is another value at
    every bias strictly between. -/
theorem heads_to_tails (h : Rat) (h0 : 0 < h) (h1 : h < 1) :
    h / (2 - h) + 2 * (1 - h) / (2 - h) = 1 ∧ h / (2 - h) ≠ h := by
  have d : 2 - h ≠ 0 := by grind
  refine ⟨by grind, ?_⟩
  intro e
  have k : h = (h / (2 - h)) * (2 - h) := by grind
  have k2 : h = h * (2 - h) := by grind
  have k3 : h * (1 - h) = 0 := by grind
  rcases Rat.mul_eq_zero.mp k3 with z | z <;> grind

/-! ## A model at any bias and any proportion -/

theorem pos_div (x y : Rat) (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  have h := Rat.mul_pos hx (Rat.inv_pos.mpr hy)
  rw [Rat.div_def]; exact h

theorem cancel (x y t : Rat) (hy : y ≠ 0) (ht : t ≠ 0) : x * t / (y * t) = x / y := by
  have yt : y * t ≠ 0 := by
    intro e
    rcases Rat.mul_eq_zero.mp e with z | z
    · exact hy z
    · exact ht z
  have k : x * t = (x / y) * (y * t) := by
    have k0 : x = (x / y) * y := by grind
    grind
  have k2 : (x / y) * (y * t) / (y * t) = x / y := by grind
  rw [k]; exact k2

/-- The six points of your measure in the uneven urn with a coin of any bias: the cell (`a` or
    `b`) with the outcome. Weights as in section A with `s = t = 1/(2 - h)`:
    `a`: heads-Monday `h c t`, tails-Monday `(1-h) c t`, tails-Tuesday `(1-h)(1-c) t`;
    `b`: heads-Tuesday `h (1-c) t`, tails-Monday `(1-h) c t`, tails-Tuesday `(1-h)(1-c) t`.
    The theorem: the weights are positive and sum to 1; given `a` each outcome has the
    recording's value given a Monday waking, and given `b` given a Tuesday waking (the
    construction); heads given a Monday ball, heads given a Tuesday ball and heads are all
    `h/(2 - h)`; and `pi(C) = c`. So the conditions of section A are met together, at every
    `0 < h < 1` and `0 < c < 1`. -/
theorem model_any_bias (h c t : Rat) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 < c) (c1 : c < 1)
    (ht : t = 1 / (2 - h)) :
    (0 < h * c * t ∧ 0 < (1 - h) * c * t ∧ 0 < (1 - h) * (1 - c) * t ∧ 0 < h * (1 - c) * t) ∧
    h * c * t + (1 - h) * c * t + (1 - h) * (1 - c) * t
      + (h * (1 - c) * t + (1 - h) * c * t + (1 - h) * (1 - c) * t) = 1 ∧
    h * c * t / ((h * c + 1 - h) * t) = h * c / (h * c + 1 - h) ∧
    (1 - h) * c * t / ((h * c + 1 - h) * t) = (1 - h) * c / (h * c + 1 - h) ∧
    (1 - h) * (1 - c) * t / ((h * c + 1 - h) * t) = (1 - h) * (1 - c) / (h * c + 1 - h) ∧
    h * (1 - c) * t / ((h * (1 - c) + 1 - h) * t) = h * (1 - c) / (h * (1 - c) + 1 - h) ∧
    (1 - h) * c * t / ((h * (1 - c) + 1 - h) * t) = (1 - h) * c / (h * (1 - c) + 1 - h) ∧
    (1 - h) * (1 - c) * t / ((h * (1 - c) + 1 - h) * t)
      = (1 - h) * (1 - c) / (h * (1 - c) + 1 - h) ∧
    h * c * t + (1 - h) * c * t + (1 - h) * (1 - c) * t = (h * c + 1 - h) * t ∧
    h * (1 - c) * t + (1 - h) * c * t + (1 - h) * (1 - c) * t = (h * (1 - c) + 1 - h) * t ∧
    h * c * t + (1 - h) * c * t + (1 - h) * c * t = c ∧
    (1 - h) * (1 - c) * t + h * (1 - c) * t + (1 - h) * (1 - c) * t = 1 - c ∧
    h * c * t / c = h / (2 - h) ∧
    h * (1 - c) * t / (1 - c) = h / (2 - h) ∧
    h * c * t + h * (1 - c) * t = h / (2 - h) := by
  obtain ⟨p1, p2, p3⟩ := denominators h c h0 h1 c0 c1
  have hd : 2 - h ≠ 0 := by grind
  have e1 : h * c + 1 - h ≠ 0 := by grind
  have e2 : h * (1 - c) + 1 - h ≠ 0 := by grind
  have q1 : 0 < 1 - h := by grind
  have q2 : 0 < 1 - c := by grind
  have tpos : 0 < t := by rw [ht]; exact pos_div 1 (2 - h) (by grind) p3
  have tz : t ≠ 0 := by grind
  have tm : t * (2 - h) = 1 := by grind
  have cz : c ≠ 0 := by grind
  have nz : 1 - c ≠ 0 := by grind
  have hh : h * t = h / (2 - h) := by grind
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Rat.mul_pos (Rat.mul_pos h0 c0) tpos
  · exact Rat.mul_pos (Rat.mul_pos q1 c0) tpos
  · exact Rat.mul_pos (Rat.mul_pos q1 q2) tpos
  · exact Rat.mul_pos (Rat.mul_pos h0 q2) tpos
  · grind
  · exact cancel _ _ t e1 tz
  · exact cancel _ _ t e1 tz
  · exact cancel _ _ t e1 tz
  · exact cancel _ _ t e2 tz
  · exact cancel _ _ t e2 tz
  · exact cancel _ _ t e2 tz
  · grind
  · grind
  · grind
  · grind
  · have k : h * c * t = (h * t) * c := by grind
    rw [k, ← hh]; grind
  · have k : h * (1 - c) * t = (h * t) * (1 - c) := by grind
    rw [k, ← hh]; grind
  · grind

/-! ## Appendix, section D: the countermodels -/

/-- Appendix, section D, 3: with the six events of `pi` as in `model_any_bias` (`t = 1/(2 - h)`) and any
    payment at each, the value at a waking is the value in `Pr` of what the run pays, times `t`. -/
theorem value_of_the_run (h c t m1 m2 t1 t2 u1 u2 : Rat) :
    (h * c * t) * m1 + (h * (1 - c) * t) * m2
      + ((1 - h) * c * t) * t1 + ((1 - h) * c * t) * t2
      + ((1 - h) * (1 - c) * t) * u1 + ((1 - h) * (1 - c) * t) * u2
    = (h * c * m1 + h * (1 - c) * m2 + (1 - h) * c * (t1 + t2)
      + (1 - h) * (1 - c) * (u1 + u2)) * t := by grind

/-- Appendix, section D, 1: `pi(a)` set to 1/2 with the fair coin and `c = 1/4`. In order: `s`, `t`,
    heads given a Monday ball, heads given a Tuesday ball, heads, `pi(C)`, Monday given tails and
    a Monday ball, and the value `(1 + c)/3` that section A derives for `pi(a)`. -/
theorem a_half_by_hand :
    (1/2 : Rat) / (1/2 * (1/4) + 1 - 1/2) = 4/5 ∧ (1/2 : Rat) / (1/2 * (1 - 1/4) + 1 - 1/2) = 4/7 ∧
    (1/2 : Rat) * (4/5) / (4/5 + (1 - 1/2) * (4/7)) = 7/19 ∧
    (1/2 : Rat) * (4/7) / ((1 - 1/2) * (4/5) + 4/7) = 5/17 ∧
    (1/2 : Rat) * (1/4) * (4/5) + 1/2 * (1 - 1/4) * (4/7) = 11/35 ∧
    (1/4 : Rat) * (4/5 + (1 - 1/2) * (4/7)) = 19/70 ∧
    (4/5 : Rat) / (4/5 + 4/7) = 7/12 ∧ (1 + 1/4 : Rat) / 3 = 5/12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The same at any `c`: Monday given tails and the ball is `(2 - c)/3`, a half at the fair urn only. -/
theorem monday_given_tails (c : Rat) (c0 : 0 < c) (c1 : c < 1) :
    (1/2) / (1/2 * c + 1 - 1/2) / ((1/2) / (1/2 * c + 1 - 1/2) + (1/2) / (1/2 * (1 - c) + 1 - 1/2))
      = (2 - c) / 3 ∧ ((2 - c) / 3 = 1/2 ↔ c = 1/2) := by
  have d1 : 1/2 * c + 1 - 1/2 ≠ 0 := by grind
  have d2 : 1/2 * (1 - c) + 1 - 1/2 ≠ 0 := by grind
  have e1 : (1/2) / (1/2 * c + 1 - 1/2) = 1 / (1 + c) := by
    have d : 1 + c ≠ 0 := by grind
    grind
  have e2 : (1/2) / (1/2 * (1 - c) + 1 - 1/2) = 1 / (2 - c) := by
    have d : 2 - c ≠ 0 := by grind
    grind
  have s : 1 / (1 + c) + 1 / (2 - c) = 3 / ((1 + c) * (2 - c)) := by
    have d : 1 + c ≠ 0 := by grind
    have d' : 2 - c ≠ 0 := by grind
    grind
  have p1 : (0 : Rat) < (1 + c) * (2 - c) := Rat.mul_pos (by grind) (by grind)
  refine ⟨?_, by constructor <;> intro e <;> grind⟩
  rw [e1, e2, s]
  have d : 1 + c ≠ 0 := by grind
  have d3 : (1 + c) * (2 - c) ≠ 0 := by grind
  grind

end PricesAndAppendix

#print axioms PricesAndAppendix.fair_price
#print axioms PricesAndAppendix.indifferent_iff
#print axioms PricesAndAppendix.edt_price
#print axioms PricesAndAppendix.at_a_fifth
#print axioms PricesAndAppendix.jill_at_a_third
#print axioms PricesAndAppendix.jill_at_a_fifth
#print axioms PricesAndAppendix.third_only_with_a_half
#print axioms PricesAndAppendix.improved_dominates
#print axioms PricesAndAppendix.improved_value
#print axioms PricesAndAppendix.clue_ends
#print axioms PricesAndAppendix.clue_price
#print axioms PricesAndAppendix.clue_price_values
#print axioms PricesAndAppendix.edt_price_any
#print axioms PricesAndAppendix.lemma_one_below
#print axioms PricesAndAppendix.lemma_one_needs
#print axioms PricesAndAppendix.lemma_one_above
#print axioms PricesAndAppendix.one_waking
#print axioms PricesAndAppendix.clue_price_any
#print axioms PricesAndAppendix.clue_fair_only_at_zero
#print axioms PricesAndAppendix.clue_needs
#print axioms PricesAndAppendix.wakings
#print axioms PricesAndAppendix.breaks_even_over_runs
#print axioms PricesAndAppendix.a_third_of_the_wakings
#print axioms PricesAndAppendix.exact_offset
#print axioms PricesAndAppendix.exact_offset_any
#print axioms PricesAndAppendix.counted_twice_names_a_third
#print axioms PricesAndAppendix.denominators
#print axioms PricesAndAppendix.fair_coin_fair_urn
#print axioms PricesAndAppendix.heads_to_tails
#print axioms PricesAndAppendix.model_any_bias
#print axioms PricesAndAppendix.six_once_three_twice
#print axioms PricesAndAppendix.any_division
#print axioms PricesAndAppendix.counted_twice
#print axioms PricesAndAppendix.a_fifth_over_runs
#print axioms PricesAndAppendix.a_half_at_the_waking
#print axioms PricesAndAppendix.proportion_iff
#print axioms PricesAndAppendix.even_urn_cells
#print axioms PricesAndAppendix.price_doubles_tails
#print axioms PricesAndAppendix.clue_minus_one
#print axioms PricesAndAppendix.value_of_the_run
#print axioms PricesAndAppendix.a_half_by_hand
#print axioms PricesAndAppendix.monday_given_tails
#print axioms PricesAndAppendix.offset_iff_cancelling
#print axioms PricesAndAppendix.even_urn_any_coin
#print axioms PricesAndAppendix.tag_swapping_lemma
#print axioms PricesAndAppendix.the_urn_redistributes
#print axioms PricesAndAppendix.given_the_ball
#print axioms PricesAndAppendix.one_kind_of_ball
#print axioms PricesAndAppendix.three_to_one
#print axioms PricesAndAppendix.the_four_events
#print axioms PricesAndAppendix.heads_below_the_coin
#print axioms PricesAndAppendix.an_import_is_right_only_at_equal_wakings
#print axioms PricesAndAppendix.one_fair_price
