/-
  Lean 4 check for the paper "Unboxing one-boxing" (Levi Spectre, draft, December 2026): the
  statements of section 4 that have no theorem of their own in the Lean files of "Your proof"
  (YourProof.lean, Displays.lean, Cases.lean, OneBoxing.lean), because they are new in this
  paper or are told here in Amin's case where "Your proof" tells them in another.

  The other calculations of the paper are in those four files (see README.txt).

  Stand-alone, Lean 4.36.0, nothing beyond Lean's own library:  lean Unboxing.lean
  The `Measure` structure, `ind`, the six points and your measure `piModel q` are copied from
  Cases.lean without change. `pi` is your measure. `piModel q` has `pi(a) = q`, at every
  `0 < q < 1`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Unboxing

/-- A standard (finitely additive) probability measure on an algebra of events
    (copied from YourProof.lean). -/
structure Measure (Ω : Type) where
  ev : (Ω → Prop) → Prop
  ev_true : ev (fun _ => True)
  ev_not : ∀ {A : Ω → Prop}, ev A → ev (fun ω => ¬ A ω)
  ev_and : ∀ {A B : Ω → Prop}, ev A → ev B → ev (fun ω => A ω ∧ B ω)
  P : (Ω → Prop) → Rat
  nonneg : ∀ {A : Ω → Prop}, ev A → 0 ≤ P A
  total : P (fun _ => True) = 1
  add : ∀ {A B : Ω → Prop}, ev A → ev B → (∀ ω, ¬ (A ω ∧ B ω)) →
    P (fun ω => A ω ∨ B ω) = P A + P B

open Classical in
/-- 1 if the statement is true, 0 if not. -/
noncomputable def ind (p : Prop) : Rat := if p then 1 else 0

theorem ind_true : ind True = 1 := by simp [ind]
theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_cases (p : Prop) : ind p = 0 ∨ ind p = 1 := by
  unfold ind; split <;> simp
set_option linter.deprecated false in
theorem ind_or {p q : Prop} (h : ¬ (p ∧ q)) : ind (p ∨ q) = ind p + ind q := by
  unfold ind
  cases Classical.em p with
  | inl hp =>
    have hq : ¬ q := fun hq => h ⟨hp, hq⟩
    rw [if_pos (Or.inl hp), if_pos hp, if_neg hq]; grind
  | inr hp =>
    cases Classical.em q with
    | inl hq => rw [if_pos (Or.inr hq), if_neg hp, if_pos hq]; grind
    | inr hq => rw [if_neg (fun x => x.elim hp hq), if_neg hp, if_neg hq]; grind

/-- A weight that is not negative, times 0 or 1, is not negative. -/
theorem wind_nonneg (w : Rat) (hw : 0 ≤ w) (p : Prop) : 0 ≤ w * ind p := by
  rcases ind_cases p with h | h <;> rw [h] <;> grind

/-- The six points ((B1) in Appendix B of "Your proof"): an outcome together with a day on which it has a waking. -/
inductive Point | R1M | R2T | R3M | R3T | R4M | R4T
  deriving DecidableEq

/-- The sets of (B2) there, written out point by point as the display lists them. -/
def Hpt : Point → Prop | .R1M => True | .R2T => True | _ => False
def Cpt : Point → Prop | .R1M => True | .R3M => True | .R3T => True | _ => False
def Mpt : Point → Prop | .R2T => False | _ => True
def Tpt : Point → Prop | .R1M => False | _ => True
def apt : Point → Prop | .R1M => True | .R3M => True | .R4M => True | _ => False
def bpt : Point → Prop | .R2T => True | .R3T => True | .R4T => True | _ => False

/-- Your measure on the six points ((B3) there): `q/3` on each Monday point, `(1-q)/3` on each Tuesday
    point (copied from YourProof.lean). -/
noncomputable def piModel (q : Rat) (hq0 : 0 < q) (hq1 : q < 1) : Measure Point where
  ev := fun _ => True
  ev_true := trivial
  ev_not := fun _ => trivial
  ev_and := fun _ _ => trivial
  P := fun E => q/3 * ind (E .R1M) + (1-q)/3 * ind (E .R2T) + q/3 * ind (E .R3M)
        + (1-q)/3 * ind (E .R3T) + q/3 * ind (E .R4M) + (1-q)/3 * ind (E .R4T)
  nonneg := by
    intro A _
    have wq : (0 : Rat) ≤ q/3 := by grind
    have wq' : (0 : Rat) ≤ (1-q)/3 := by grind
    have h1 := wind_nonneg (q/3) wq (A .R1M); have h2 := wind_nonneg ((1-q)/3) wq' (A .R2T)
    have h3 := wind_nonneg (q/3) wq (A .R3M); have h4 := wind_nonneg ((1-q)/3) wq' (A .R3T)
    have h5 := wind_nonneg (q/3) wq (A .R4M); have h6 := wind_nonneg ((1-q)/3) wq' (A .R4T)
    grind
  total := by simp only [ind_true]; grind
  add := by
    intro A B _ _ h
    have h1 := ind_or (h .R1M); have h2 := ind_or (h .R2T); have h3 := ind_or (h .R3M)
    have h4 := ind_or (h .R3T); have h5 := ind_or (h .R4M); have h6 := ind_or (h .R4T)
    simp only [h1, h2, h3, h4, h5, h6]; grind

/-! ## Section 4: the two sides of the ticket

"If she buys the ticket, she pays you your price and you pay her 1 on heads and nothing on tails.
If she sells it, you pay her your price and she pays you 1 on heads and nothing on tails. One side
is heads and the other is tails: selling the ticket at a price x is the same as buying, at 1 - x,
a ticket that pays 1 on tails." -/

/-- What the buyer of a ticket that pays 1 on heads has, at price `x`. -/
def buysHeads (x : Rat) (heads : Bool) : Rat := (if heads then 1 else 0) - x
/-- What the seller of that ticket has. -/
def sellsHeads (x : Rat) (heads : Bool) : Rat := x - (if heads then 1 else 0)
/-- What the buyer of a ticket that pays 1 on tails has, at price `y`. -/
def buysTails (y : Rat) (heads : Bool) : Rat := (if heads then 0 else 1) - y

/-- The buyer has `1 - x` on heads and `-x` on tails; the seller has `x - 1` on heads and `x` on
    tails; what one side has the other pays. -/
theorem the_two_sides (x : Rat) :
    buysHeads x true = 1 - x ∧ buysHeads x false = -x ∧
    sellsHeads x true = x - 1 ∧ sellsHeads x false = x ∧
    (∀ heads, buysHeads x heads + sellsHeads x heads = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [buysHeads]
  · simp [buysHeads] <;> grind
  · simp [sellsHeads]
  · simp [sellsHeads] <;> grind
  · intro heads; cases heads <;> simp [buysHeads, sellsHeads] <;> grind

/-- "selling the ticket at a price x is the same as buying, at 1 - x, a ticket that pays 1 on
    tails": the two have the same amount on heads and the same amount on tails. -/
theorem selling_is_buying_tails (x : Rat) (heads : Bool) :
    sellsHeads x heads = buysTails (1 - x) heads := by
  cases heads <;> simp [sellsHeads, buysTails] <;> grind

/-- "the answer to this question is the same as the previous one, i.e., 1/3 for heads and 2/3 for
    tails": in your measure, at every `pi(a) = q`, heads has 1/3 and tails 2/3; the ticket on
    tails at a price `y` is worth `pi(not H)(1 - y) - pi(H) y = 2/3 - y`, which is 0 exactly at
    `y = 2/3`; and 2/3 is 1 less the 1/3 of display (6). -/
theorem tails_price (q : Rat) (hq0 : 0 < q) (hq1 : q < 1) (y : Rat) :
    (piModel q hq0 hq1).P Hpt = 1/3 ∧ (piModel q hq0 hq1).P (fun x => ¬ Hpt x) = 2/3 ∧
    (piModel q hq0 hq1).P (fun x => ¬ Hpt x) * (1 - y) - (piModel q hq0 hq1).P Hpt * y = 2/3 - y ∧
    ((piModel q hq0 hq1).P (fun x => ¬ Hpt x) * (1 - y) - (piModel q hq0 hq1).P Hpt * y = 0
      ↔ y = 2/3) ∧
    (1:Rat) - 1/3 = 2/3 := by
  have hH : (piModel q hq0 hq1).P Hpt = 1/3 := by
    simp [piModel, Hpt, ind_true, ind_false] <;> grind
  have hT : (piModel q hq0 hq1).P (fun x => ¬ Hpt x) = 2/3 := by
    simp [piModel, Hpt, ind_true, ind_false] <;> grind
  rw [hH, hT]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> grind

/-! ## Section 4: the book, told in Amin's case

"Imagine a planning stage, before the experiment, at which a first bet is given, +8 on heads and
-7 on tails, worth +1/2 at the coin's 1/2. ...
On heads it costs you 9. On tails it pays 6 ... the book gives `deal' at a waking the value
1/3(-9) + 2/3(6) = +1. The two bets together lose 1 on heads and 1 on tails. Suppose instead that
you receive 3 at each tails waking at which you say `deal' ... 1/3(-9) + 1/3(3) + 1/3(3) = -1."

In Cases.lean of "Your proof" (`schwarz_book`) this is stated on Sleeping Beauty's three wakings at a third each.
Here it is stated on your measure in Amin's case, `piModel q`, where heads has a Monday waking or
a Tuesday one. -/

/-- At every `pi(a) = q`: the first bet is worth 1/2 at the coin's 1/2; `deal' as the book counts
    it is worth `pi(H)(-9) + pi(not H)(6) = 1`; the two bets together give -1 on heads and -1 on
    tails; the improved bet, with each tails waking at its own probability, is worth
    `pi(H)(-9) + pi(not H and a)(3) + pi(not H and b)(3) = -1`.
    The two tails wakings have `2q/3` and `2(1-q)/3`. They add up to 2/3 at every `q`, and each
    is 1/3 exactly at `q = 1/2`. So the display's three thirds are the values at `pi(a) = 1/2`,
    and its sum, -1, is the value at every `pi(a)`. -/
theorem book_in_amins_case (q : Rat) (hq0 : 0 < q) (hq1 : q < 1) :
    (1:Rat)/2 * 8 + 1/2 * (-7) = 1/2 ∧
    (piModel q hq0 hq1).P Hpt * (-9) + (piModel q hq0 hq1).P (fun x => ¬ Hpt x) * 6 = 1 ∧
    (8:Rat) + (-9) = -1 ∧ (-7:Rat) + 6 = -1 ∧
    (piModel q hq0 hq1).P Hpt * (-9)
      + (piModel q hq0 hq1).P (fun x => ¬ Hpt x ∧ apt x) * 3
      + (piModel q hq0 hq1).P (fun x => ¬ Hpt x ∧ bpt x) * 3 = -1 ∧
    (piModel q hq0 hq1).P (fun x => ¬ Hpt x ∧ apt x) = 2*q/3 ∧
    (piModel q hq0 hq1).P (fun x => ¬ Hpt x ∧ bpt x) = 2*(1-q)/3 ∧
    (piModel q hq0 hq1).P (fun x => ¬ Hpt x ∧ apt x)
      + (piModel q hq0 hq1).P (fun x => ¬ Hpt x ∧ bpt x) = 2/3 ∧
    ((piModel q hq0 hq1).P (fun x => ¬ Hpt x ∧ apt x) = 1/3 ↔ q = 1/2) ∧
    ((piModel q hq0 hq1).P (fun x => ¬ Hpt x ∧ bpt x) = 1/3 ↔ q = 1/2) ∧
    (1:Rat)/3 * (-9) + 1/3 * 3 + 1/3 * 3 = -1 := by
  have hH : (piModel q hq0 hq1).P Hpt = 1/3 := by
    simp [piModel, Hpt, ind_true, ind_false] <;> grind
  have hT : (piModel q hq0 hq1).P (fun x => ¬ Hpt x) = 2/3 := by
    simp [piModel, Hpt, ind_true, ind_false] <;> grind
  have hTa : (piModel q hq0 hq1).P (fun x => ¬ Hpt x ∧ apt x) = 2*q/3 := by
    simp [piModel, Hpt, apt, ind_true, ind_false] <;> grind
  have hTb : (piModel q hq0 hq1).P (fun x => ¬ Hpt x ∧ bpt x) = 2*(1-q)/3 := by
    simp [piModel, Hpt, bpt, ind_true, ind_false] <;> grind
  rw [hH, hT, hTa, hTb]
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The heads waking in Amin's case is on Monday or on Tuesday: `pi(H and a) = q/3`,
    `pi(H and b) = (1-q)/3`, together the 1/3 of heads. -/
theorem heads_wakings (q : Rat) (hq0 : 0 < q) (hq1 : q < 1) :
    (piModel q hq0 hq1).P (fun x => Hpt x ∧ apt x) = q/3 ∧
    (piModel q hq0 hq1).P (fun x => Hpt x ∧ bpt x) = (1-q)/3 ∧
    q/3 + (1-q)/3 = (1:Rat)/3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [piModel, Hpt, apt, ind_true, ind_false] <;> grind
  · simp [piModel, Hpt, bpt, ind_true, ind_false] <;> grind
  · grind

end Unboxing

#print axioms Unboxing.the_two_sides
#print axioms Unboxing.selling_is_buying_tails
#print axioms Unboxing.tails_price
#print axioms Unboxing.book_in_amins_case
#print axioms Unboxing.heads_wakings
