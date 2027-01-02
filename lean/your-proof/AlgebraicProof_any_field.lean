/-
  A Lean 4 check of section 6 of "Your proof, here and now" as it stands in Draft 4 (1 Jan 2027):
  the algebraic proof, part 2 ((11') and (12'), any coin and any urn), the statement of what the
  algebraic proof proves (items 1 to 3), the algebraic converse, and the two ends of the urn
  (Monday balls only, Tuesday balls only). With them, the places of the paper that use these
  results: footnote 6 (section 1.3), the prices of section 4 at any value of heads, and
  sections 7.1 to 7.3 and 8.1.

  Part 1 of the algebraic proof, displays (8) to (13) with the fair coin, is in Displays.lean.
  Here it is the case h = 1/2 of part 2 (`part1_is_a_case`).

  Checked by Lean 4.36.0 with nothing beyond Lean's own library. Standalone: the `Measure`
  structure and the lemmas it needs are copied from Displays_any_field.lean.

  ANY ORDERED FIELD VERSION: AlgebraicProof.lean with values in any ordered field `K`, the real
  numbers included. The statements are those of AlgebraicProof.lean with `K` for `Rat`.

  The letters are the paper's: `π` is your measure, and `Pr` is the recording's; `h` is the value
  of `Pr(H)`, `c` the value of `Pr(C)`; `A'` is `π(a)/Pr([M])` and `B'` is `π(b)/Pr([T])`.
  Independence is stated as in section 1.2: `Pr(H ∧ C) = Pr(H) · Pr(C)`.

  How to read this file against the paper: each theorem carries, in its comment, the display or
  the sentence it states and any choice made in stating it. What Lean certifies is that each
  statement follows from the hypotheses written in front of it. That a statement says what the
  paper's sentence says is checked by reading the two side by side.

  A recurring choice: two cells `a`, `b` are taken as exclusive and exhaustive as sets, as in
  Appendix B; this gives (4), `π(a ∧ b) = 0`, `π(a ∨ b) = 1`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace AlgebraicProof

/-! Any ordered field: `K` carries the core-Lean classes that `grind` uses for field arithmetic
    and a linear order. The real numbers, the rationals and every ordered field are instances
    (given those instances). -/
attribute [local instance] Lean.Grind.Semiring.natCast
set_option linter.unusedSectionVars false

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

theorem kmul_nonneg {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  Lean.Grind.OrderedRing.mul_nonneg hx hy
theorem kmul_pos {x y : K} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  Lean.Grind.OrderedRing.mul_pos hx hy
theorem kmul_le_mul_of_nonneg_left {x y z : K} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y :=
  Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h hz
theorem kmul_lt_mul_of_pos_right {x y z : K} (h : x < y) (hz : 0 < z) : x * z < y * z :=
  Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h hz
theorem kle_trans {x y z : K} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by grind
theorem kle_of_lt {x y : K} (h : x < y) : x ≤ y := by grind
theorem kinv_pos {y : K} (hy : 0 < y) : 0 < y⁻¹ := by
  rcases (Std.le_total : y⁻¹ ≤ 0 ∨ 0 ≤ y⁻¹) with h | h
  · have h1 : y * y⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
    have h2 : y * y⁻¹ ≤ y * 0 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h (by grind)
    grind
  · have h1 : y * y⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
    have h3 : y⁻¹ ≠ 0 := fun e => by rw [e] at h1; grind
    grind
theorem kdiv_def (x y : K) : x / y = x * y⁻¹ := by grind
theorem kpow_succ (x : K) (n : Nat) : x^(n+1) = x^n * x := by grind
theorem kcancel (a b u : K) (hu : u ≠ 0) : (a*u)/(b*u) = a/b := by
  have e := Lean.Grind.Field.inv_mul b u
  have w : u * u⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hu
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv, e]
  calc a * u * (b⁻¹ * u⁻¹) = a * b⁻¹ * (u * u⁻¹) := by grind
    _ = a * b⁻¹ := by rw [w]; grind
theorem knatcast_nonneg (N : Nat) : (0:K) ≤ (N : K) := Lean.Grind.OrderedRing.natCast_nonneg

theorem pos_div (x y : K) (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  have h := kmul_pos hx (kinv_pos hy)
  rw [kdiv_def]; exact h

/-! ## Arithmetic, as statements about rational numbers alone -/

theorem arithCells (PX xa xna y z xb w pa pb pab pbna por pnor r : K)
    (s1 : PX = xa + xna) (s2 : xna = y + z) (s3 : xb = w + y) (s4 : por = pa + pbna)
    (s5 : pb = pab + pbna) (n1 : w ≤ pab) (p1 : 0 ≤ w) (s6 : por + pnor = 1)
    (n2 : z ≤ pnor) (p2 : 0 ≤ z) (a_pos : pa ≠ 0) (b_pos : pb ≠ 0)
    (ra : xa / pa = r) (rb : xb / pb = r)
    (h_and : pab = 0) (h_or : por = 1) : PX = r := by grind

theorem arithST (PX x1 x2 b b' : K) (s : PX = x1 + x2) (c : b + b' = 1)
    (hb : b ≠ 0) (hb' : b' ≠ 0) (h : x1 / b = x2 / b') : PX = x1 / b := by grind

theorem arith4 (PY yh yn b1 b2 b3 b4 a1 a2 a3 a4 : K) (s1 : PY = yh + yn) (s2 : yh = b1 + b2)
    (s3 : yn = b3 + b4) (e1 : b1 = a1) (e2 : b2 = a2) (e3 : b3 = a3) (e4 : b4 = a4) :
    PY = a1 + a2 + a3 + a4 := by grind

theorem arithDecomp (PX xa xb a1 a2 a3 a4 b1 b2 b3 b4 : K) (s : PX = xa + xb)
    (sa : xa = a1 + a2 + a3 + a4) (sb : xb = b1 + b2 + b3 + b4) :
    PX = a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 := by grind

theorem arithMul (pxb pL pb q v : K) (hB : pb = q) (hq : q ≠ 0) (e : pxb = pL)
    (h : pxb / pb = v) : pL = q * v := by grind

theorem lt_le (x y : K) (h : x < y) : x ≤ y := by grind

/-- A standard (finitely additive) probability measure on an algebra of events
    (copied from YourProof.lean). -/
structure Measure (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] (Ω : Type) where
  ev : (Ω → Prop) → Prop
  ev_true : ev (fun _ => True)
  ev_not : ∀ {A : Ω → Prop}, ev A → ev (fun ω => ¬ A ω)
  ev_and : ∀ {A B : Ω → Prop}, ev A → ev B → ev (fun ω => A ω ∧ B ω)
  P : (Ω → Prop) → K
  nonneg : ∀ {A : Ω → Prop}, ev A → 0 ≤ P A
  total : P (fun _ => True) = 1
  add : ∀ {A B : Ω → Prop}, ev A → ev B → (∀ ω, ¬ (A ω ∧ B ω)) →
    P (fun ω => A ω ∨ B ω) = P A + P B

namespace Measure

variable {Ω : Type} (m : Measure K Ω)

/-- The conditional probability: the ratio of two values of the measure. -/
def cond (X B : Ω → Prop) : K := m.P (fun ω => X ω ∧ B ω) / m.P B

theorem Pcongr {A B : Ω → Prop} (h : ∀ ω, A ω ↔ B ω) : m.P A = m.P B := by
  have e : A = B := funext fun ω => propext (h ω)
  rw [e]

theorem ev_or {A B : Ω → Prop} (hA : m.ev A) (hB : m.ev B) : m.ev (fun ω => A ω ∨ B ω) := by
  have h := m.ev_not (m.ev_and (m.ev_not hA) (m.ev_not hB))
  have e : (fun ω => ¬ (¬ A ω ∧ ¬ B ω)) = (fun ω => A ω ∨ B ω) := by
    funext ω; apply propext; constructor
    · intro h; cases Classical.em (A ω) with
      | inl a => exact Or.inl a
      | inr na => cases Classical.em (B ω) with
        | inl b => exact Or.inr b
        | inr nb => exact absurd ⟨na, nb⟩ h
    · intro h ⟨na, nb⟩; cases h with
      | inl a => exact na a
      | inr b => exact nb b
  rw [e] at h; exact h

theorem split {X B : Ω → Prop} (hX : m.ev X) (hB : m.ev B) :
    m.P X = m.P (fun ω => X ω ∧ B ω) + m.P (fun ω => X ω ∧ ¬ B ω) := by
  have h := m.add (m.ev_and hX hB) (m.ev_and hX (m.ev_not hB))
    (by intro ω h; exact h.2.2 h.1.2)
  have e : (fun ω => (X ω ∧ B ω) ∨ (X ω ∧ ¬ B ω)) = X := by
    funext ω; apply propext; constructor
    · intro h; cases h with
      | inl h => exact h.1
      | inr h => exact h.1
    · intro x; cases Classical.em (B ω) with
      | inl b => exact Or.inl ⟨x, b⟩
      | inr nb => exact Or.inr ⟨x, nb⟩
  rw [e] at h; exact h

theorem compl {B : Ω → Prop} (hB : m.ev B) : m.P B + m.P (fun ω => ¬ B ω) = 1 := by
  have h := m.split m.ev_true hB
  have e1 : (fun ω => True ∧ B ω) = B := by funext ω; simp
  have e2 : (fun ω => True ∧ ¬ B ω) = (fun ω => ¬ B ω) := by funext ω; simp
  rw [e1, e2, m.total] at h; exact h.symm

theorem mono {A B : Ω → Prop} (hA : m.ev A) (hB : m.ev B) (h : ∀ ω, A ω → B ω) :
    m.P A ≤ m.P B := by
  have s := m.split hB hA
  have e : (fun ω => B ω ∧ A ω) = A := by
    funext ω; apply propext; exact ⟨fun h => h.2, fun a => ⟨h ω a, a⟩⟩
  rw [e] at s
  have n := m.nonneg (m.ev_and hB (m.ev_not hA))
  grind

theorem P_false : m.P (fun _ => False) = 0 := by
  have c := m.compl m.ev_true
  have e : (fun (_ : Ω) => ¬ True) = (fun _ => False) := by funext ω; simp
  rw [e, m.total] at c
  grind

/-- Sure Thing (end of section 1.3), copied from YourProof.lean. -/
theorem sure_thing {X B : Ω → Prop} (hX : m.ev X) (hB : m.ev B)
    (hB0 : m.P B ≠ 0) (hB1 : m.P (fun ω => ¬ B ω) ≠ 0)
    (h : m.cond X B = m.cond X (fun ω => ¬ B ω)) :
    m.P X = m.cond X B := by
  have s := m.split hX hB
  have c := m.compl hB
  unfold cond at *
  exact arithST _ _ _ _ _ s c hB0 hB1 h

/-- Sure Thing over two cells that partition the measure, copied from YourProof.lean. -/
theorem sure_thing_cells {X a b : Ω → Prop} {r : K} (hX : m.ev X) (ha : m.ev a) (hb : m.ev b)
    (a_pos : m.P a ≠ 0) (b_pos : m.P b ≠ 0)
    (ra : m.cond X a = r) (rb : m.cond X b = r)
    (h_and : m.P (fun ω => a ω ∧ b ω) = 0) (h_or : m.P (fun ω => a ω ∨ b ω) = 1) :
    m.P X = r := by
  have s1 := m.split hX ha
  have s2 := m.split (m.ev_and hX (m.ev_not ha)) hb
  have s3 := m.split (m.ev_and hX hb) ha
  have s4 := m.split (m.ev_or ha hb) ha
  have e4a : (fun ω => (a ω ∨ b ω) ∧ a ω) = a := by
    funext ω; apply propext; exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
  have e4b : (fun ω => (a ω ∨ b ω) ∧ ¬ a ω) = (fun ω => b ω ∧ ¬ a ω) := by
    funext ω; apply propext; constructor
    · intro h; cases h.1 with
      | inl x => exact absurd x h.2
      | inr x => exact ⟨x, h.2⟩
    · intro h; exact ⟨Or.inr h.1, h.2⟩
  rw [e4a, e4b] at s4
  have s5 := m.split hb ha
  have e5 : (fun ω => b ω ∧ a ω) = (fun ω => a ω ∧ b ω) := by
    funext ω; apply propext; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [e5] at s5
  have n1 : m.P (fun ω => (X ω ∧ b ω) ∧ a ω) ≤ m.P (fun ω => a ω ∧ b ω) :=
    m.mono (m.ev_and (m.ev_and hX hb) ha) (m.ev_and ha hb) (fun ω h => ⟨h.2, h.1.2⟩)
  have p1 := m.nonneg (m.ev_and (m.ev_and hX hb) ha)
  have s6 := m.compl (m.ev_or ha hb)
  have n2 : m.P (fun ω => (X ω ∧ ¬ a ω) ∧ ¬ b ω) ≤ m.P (fun ω => ¬ (a ω ∨ b ω)) :=
    m.mono (m.ev_and (m.ev_and hX (m.ev_not ha)) (m.ev_not hb)) (m.ev_not (m.ev_or ha hb))
      (fun ω h x => x.elim h.1.2 h.2)
  have p2 := m.nonneg (m.ev_and (m.ev_and hX (m.ev_not ha)) (m.ev_not hb))
  have e7 : (fun ω => (X ω ∧ ¬ a ω) ∧ b ω) = (fun ω => (X ω ∧ b ω) ∧ ¬ a ω) := by
    funext ω; apply propext; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [e7] at s2
  unfold cond at ra rb
  exact arithCells _ _ _ _ _ _ _ _ _ _ _ _ _ _ s1 s2 s3 s4 s5 n1 p1 s6 n2 p2 a_pos b_pos ra rb
    h_and h_or

/-- Two exclusive and exhaustive sets: the partition (4) follows. -/
theorem part_and {a b : Ω → Prop} (excl : ∀ ω, ¬ (a ω ∧ b ω)) :
    m.P (fun ω => a ω ∧ b ω) = 0 := by
  rw [m.Pcongr (B := fun _ => False) (fun ω => ⟨fun h => excl ω h, fun h => h.elim⟩)]
  exact m.P_false

theorem part_or {a b : Ω → Prop} (exh : ∀ ω, a ω ∨ b ω) : m.P (fun ω => a ω ∨ b ω) = 1 := by
  rw [m.Pcongr (B := fun _ => True) (fun ω => ⟨fun _ => trivial, fun _ => exh ω⟩)]
  exact m.total

theorem part_sum {a b : Ω → Prop} (ha : m.ev a) (hb : m.ev b) (excl : ∀ ω, ¬ (a ω ∧ b ω))
    (exh : ∀ ω, a ω ∨ b ω) : m.P a + m.P b = 1 := by
  have h := m.add ha hb excl
  rw [m.part_or exh] at h; exact h.symm

theorem split_cells {X a b : Ω → Prop} (hX : m.ev X) (ha : m.ev a) (hb : m.ev b)
    (excl : ∀ ω, ¬ (a ω ∧ b ω)) (exh : ∀ ω, a ω ∨ b ω) :
    m.P X = m.P (fun ω => X ω ∧ a ω) + m.P (fun ω => X ω ∧ b ω) := by
  have h := m.add (m.ev_and hX ha) (m.ev_and hX hb) (fun ω h => excl ω ⟨h.1.2, h.2.2⟩)
  have e : m.P X = m.P (fun ω => (X ω ∧ a ω) ∨ (X ω ∧ b ω)) :=
    m.Pcongr (fun ω => by have := exh ω; grind)
  exact e.trans h

theorem split4 {Y H C : Ω → Prop} (hY : m.ev Y) (hH : m.ev H) (hC : m.ev C) :
    m.P Y = m.P (fun ω => Y ω ∧ (H ω ∧ C ω)) + m.P (fun ω => Y ω ∧ (H ω ∧ ¬ C ω))
      + m.P (fun ω => Y ω ∧ (¬ H ω ∧ C ω)) + m.P (fun ω => Y ω ∧ (¬ H ω ∧ ¬ C ω)) := by
  have s1 := m.split hY hH
  have s2 := m.split (m.ev_and hY hH) hC
  have s3 := m.split (m.ev_and hY (m.ev_not hH)) hC
  have e1 : m.P (fun ω => (Y ω ∧ H ω) ∧ C ω) = m.P (fun ω => Y ω ∧ (H ω ∧ C ω)) :=
    m.Pcongr (fun ω => by grind)
  have e2 : m.P (fun ω => (Y ω ∧ H ω) ∧ ¬ C ω) = m.P (fun ω => Y ω ∧ (H ω ∧ ¬ C ω)) :=
    m.Pcongr (fun ω => by grind)
  have e3 : m.P (fun ω => (Y ω ∧ ¬ H ω) ∧ C ω) = m.P (fun ω => Y ω ∧ (¬ H ω ∧ C ω)) :=
    m.Pcongr (fun ω => by grind)
  have e4 : m.P (fun ω => (Y ω ∧ ¬ H ω) ∧ ¬ C ω) = m.P (fun ω => Y ω ∧ (¬ H ω ∧ ¬ C ω)) :=
    m.Pcongr (fun ω => by grind)
  exact arith4 _ _ _ _ _ _ _ _ _ _ _ s1 s2 s3 e1 e2 e3 e4

theorem inter_line {X L : Ω → Prop} (h : ∀ ω, L ω → X ω) : m.P (fun ω => X ω ∧ L ω) = m.P L :=
  m.Pcongr (fun ω => ⟨fun x => x.2, fun l => ⟨h ω l, l⟩⟩)

theorem inter_zero {X L : Ω → Prop} (h : ∀ ω, L ω → ¬ X ω) : m.P (fun ω => X ω ∧ L ω) = 0 := by
  rw [m.Pcongr (B := fun _ => False) (fun ω => ⟨fun x => h ω x.2 x.1, fun f => f.elim⟩)]
  exact m.P_false

/-- `π(X ∧ B) = π(B) π(X | B)` read backwards: a value from a conditional value. -/
theorem line_from_cond {X B L : Ω → Prop} {q v : K} (hB : m.P B = q) (hq : q ≠ 0)
    (h : m.cond X B = v) (e : ∀ ω, (X ω ∧ B ω) ↔ L ω) : m.P L = q * v := by
  have e2 := m.Pcongr e
  unfold cond at h
  exact arithMul _ _ _ _ _ hB hq e2 h

end Measure

/-! ## The recording's events and the lines of a measure partitioned by two cells -/

/-- You are awakened on Monday: heads with a Monday ball, or tails. -/
def M {Ω : Type} (H C : Ω → Prop) : Ω → Prop := fun ω => (H ω ∧ C ω) ∨ ¬ H ω
/-- You are awakened on Tuesday: heads with a Tuesday ball, or tails. -/
def T {Ω : Type} (H C : Ω → Prop) : Ω → Prop := fun ω => (H ω ∧ ¬ C ω) ∨ ¬ H ω
/-- You are awakened on the day the ball marks: a Monday ball and a Monday waking, or a Tuesday
    ball and a Tuesday waking. It takes place on every outcome. -/
def ballDay {Ω : Type} (H C : Ω → Prop) : Ω → Prop :=
  fun ω => (C ω ∧ M H C ω) ∨ (¬ C ω ∧ T H C ω)
/-- You are awakened on the other day. It takes place exactly on tails. -/
def otherDay {Ω : Type} (H C : Ω → Prop) : Ω → Prop :=
  fun ω => (C ω ∧ T H C ω) ∨ (¬ C ω ∧ M H C ω)

/-- The eight conjunctions of a cell with a coin-and-ball outcome (the paper's "lines"). -/
def aHC {Ω : Type} (a H C : Ω → Prop) : Ω → Prop := fun ω => a ω ∧ H ω ∧ C ω
def aHn {Ω : Type} (a H C : Ω → Prop) : Ω → Prop := fun ω => a ω ∧ H ω ∧ ¬ C ω
def anC {Ω : Type} (a H C : Ω → Prop) : Ω → Prop := fun ω => a ω ∧ ¬ H ω ∧ C ω
def ann {Ω : Type} (a H C : Ω → Prop) : Ω → Prop := fun ω => a ω ∧ ¬ H ω ∧ ¬ C ω
def bHC {Ω : Type} (b H C : Ω → Prop) : Ω → Prop := fun ω => b ω ∧ H ω ∧ C ω
def bHn {Ω : Type} (b H C : Ω → Prop) : Ω → Prop := fun ω => b ω ∧ H ω ∧ ¬ C ω
def bnC {Ω : Type} (b H C : Ω → Prop) : Ω → Prop := fun ω => b ω ∧ ¬ H ω ∧ C ω
def bnn {Ω : Type} (b H C : Ω → Prop) : Ω → Prop := fun ω => b ω ∧ ¬ H ω ∧ ¬ C ω

macro "lterm" : tactic => `(tactic| first
  | (apply Measure.inter_line; intro ω;
     simp only [aHC, aHn, anC, ann, bHC, bHn, bnC, bnn, M, T] <;> grind)
  | (apply Measure.inter_zero; intro ω;
     simp only [aHC, aHn, anC, ann, bHC, bHn, bnC, bnn, M, T] <;> grind))

section Lines

variable {Ω : Type} (m : Measure K Ω) {a b H C : Ω → Prop}
  (ha : m.ev a) (hb : m.ev b) (hH : m.ev H) (hC : m.ev C)
  (excl : ∀ ω, ¬ (a ω ∧ b ω)) (exh : ∀ ω, a ω ∨ b ω)
include ha hb hH hC excl exh

/-- Every event is the sum of its parts in the eight lines. -/
theorem decomp {X : Ω → Prop} (hX : m.ev X) :
    m.P X = m.P (fun ω => X ω ∧ aHC a H C ω) + m.P (fun ω => X ω ∧ aHn a H C ω)
      + m.P (fun ω => X ω ∧ anC a H C ω) + m.P (fun ω => X ω ∧ ann a H C ω)
      + m.P (fun ω => X ω ∧ bHC b H C ω) + m.P (fun ω => X ω ∧ bHn b H C ω)
      + m.P (fun ω => X ω ∧ bnC b H C ω) + m.P (fun ω => X ω ∧ bnn b H C ω) := by
  have s := m.split_cells hX ha hb excl exh
  have sa := m.split4 (m.ev_and hX ha) hH hC
  have sb := m.split4 (m.ev_and hX hb) hH hC
  have e1 : m.P (fun ω => (X ω ∧ a ω) ∧ (H ω ∧ C ω)) = m.P (fun ω => X ω ∧ aHC a H C ω) :=
    m.Pcongr (fun ω => by simp only [aHC]; grind)
  have e2 : m.P (fun ω => (X ω ∧ a ω) ∧ (H ω ∧ ¬ C ω)) = m.P (fun ω => X ω ∧ aHn a H C ω) :=
    m.Pcongr (fun ω => by simp only [aHn]; grind)
  have e3 : m.P (fun ω => (X ω ∧ a ω) ∧ (¬ H ω ∧ C ω)) = m.P (fun ω => X ω ∧ anC a H C ω) :=
    m.Pcongr (fun ω => by simp only [anC]; grind)
  have e4 : m.P (fun ω => (X ω ∧ a ω) ∧ (¬ H ω ∧ ¬ C ω)) = m.P (fun ω => X ω ∧ ann a H C ω) :=
    m.Pcongr (fun ω => by simp only [ann]; grind)
  have f1 : m.P (fun ω => (X ω ∧ b ω) ∧ (H ω ∧ C ω)) = m.P (fun ω => X ω ∧ bHC b H C ω) :=
    m.Pcongr (fun ω => by simp only [bHC]; grind)
  have f2 : m.P (fun ω => (X ω ∧ b ω) ∧ (H ω ∧ ¬ C ω)) = m.P (fun ω => X ω ∧ bHn b H C ω) :=
    m.Pcongr (fun ω => by simp only [bHn]; grind)
  have f3 : m.P (fun ω => (X ω ∧ b ω) ∧ (¬ H ω ∧ C ω)) = m.P (fun ω => X ω ∧ bnC b H C ω) :=
    m.Pcongr (fun ω => by simp only [bnC]; grind)
  have f4 : m.P (fun ω => (X ω ∧ b ω) ∧ (¬ H ω ∧ ¬ C ω)) = m.P (fun ω => X ω ∧ bnn b H C ω) :=
    m.Pcongr (fun ω => by simp only [bnn]; grind)
  rw [e1, e2, e3, e4] at sa
  rw [f1, f2, f3, f4] at sb
  exact arithDecomp _ _ _ _ _ _ _ _ _ _ _ s sa sb

theorem decomp_eval {X : Ω → Prop} (hX : m.ev X) {v1 v2 v3 v4 v5 v6 v7 v8 : K}
    (h1 : m.P (fun ω => X ω ∧ aHC a H C ω) = v1) (h2 : m.P (fun ω => X ω ∧ aHn a H C ω) = v2)
    (h3 : m.P (fun ω => X ω ∧ anC a H C ω) = v3) (h4 : m.P (fun ω => X ω ∧ ann a H C ω) = v4)
    (h5 : m.P (fun ω => X ω ∧ bHC b H C ω) = v5) (h6 : m.P (fun ω => X ω ∧ bHn b H C ω) = v6)
    (h7 : m.P (fun ω => X ω ∧ bnC b H C ω) = v7) (h8 : m.P (fun ω => X ω ∧ bnn b H C ω) = v8) :
    m.P X = v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 := by
  rw [decomp m ha hb hH hC excl exh hX, h1, h2, h3, h4, h5, h6, h7, h8]

theorem P_true : m.P (fun _ => True) = m.P (aHC a H C) + m.P (aHn a H C) + m.P (anC a H C)
    + m.P (ann a H C) + m.P (bHC b H C) + m.P (bHn b H C) + m.P (bnC b H C) + m.P (bnn b H C) :=
  decomp_eval m ha hb hH hC excl exh m.ev_true (by lterm) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_H : m.P H = m.P (aHC a H C) + m.P (aHn a H C) + 0 + 0
    + m.P (bHC b H C) + m.P (bHn b H C) + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh hH (by lterm) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_C : m.P C = m.P (aHC a H C) + 0 + m.P (anC a H C) + 0
    + m.P (bHC b H C) + 0 + m.P (bnC b H C) + 0 :=
  decomp_eval m ha hb hH hC excl exh hC (by lterm) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_nC : m.P (fun ω => ¬ C ω) = 0 + m.P (aHn a H C) + 0 + m.P (ann a H C)
    + 0 + m.P (bHn b H C) + 0 + m.P (bnn b H C) :=
  decomp_eval m ha hb hH hC excl exh (m.ev_not hC) (by lterm) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_HC : m.P (fun ω => H ω ∧ C ω) = m.P (aHC a H C) + 0 + 0 + 0
    + m.P (bHC b H C) + 0 + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and hH hC) (by lterm) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_HnC : m.P (fun ω => H ω ∧ ¬ C ω) = 0 + m.P (aHn a H C) + 0 + 0
    + 0 + m.P (bHn b H C) + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and hH (m.ev_not hC)) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_nHC : m.P (fun ω => ¬ H ω ∧ C ω) = 0 + 0 + m.P (anC a H C) + 0
    + 0 + 0 + m.P (bnC b H C) + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and (m.ev_not hH) hC) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_nHnC : m.P (fun ω => ¬ H ω ∧ ¬ C ω) = 0 + 0 + 0 + m.P (ann a H C)
    + 0 + 0 + 0 + m.P (bnn b H C) :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and (m.ev_not hH) (m.ev_not hC)) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_a : m.P a = m.P (aHC a H C) + m.P (aHn a H C) + m.P (anC a H C) + m.P (ann a H C)
    + 0 + 0 + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh ha (by lterm) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_b : m.P b = 0 + 0 + 0 + 0
    + m.P (bHC b H C) + m.P (bHn b H C) + m.P (bnC b H C) + m.P (bnn b H C) :=
  decomp_eval m ha hb hH hC excl exh hb (by lterm) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_Ha : m.P (fun ω => H ω ∧ a ω) = m.P (aHC a H C) + m.P (aHn a H C) + 0 + 0
    + 0 + 0 + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and hH ha) (by lterm) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_Hb : m.P (fun ω => H ω ∧ b ω) = 0 + 0 + 0 + 0
    + m.P (bHC b H C) + m.P (bHn b H C) + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and hH hb) (by lterm) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_aC : m.P (fun ω => a ω ∧ C ω) = m.P (aHC a H C) + 0 + m.P (anC a H C) + 0
    + 0 + 0 + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and ha hC) (by lterm) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_anC : m.P (fun ω => a ω ∧ ¬ C ω) = 0 + m.P (aHn a H C) + 0 + m.P (ann a H C)
    + 0 + 0 + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and ha (m.ev_not hC)) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_bC : m.P (fun ω => b ω ∧ C ω) = 0 + 0 + 0 + 0
    + m.P (bHC b H C) + 0 + m.P (bnC b H C) + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and hb hC) (by lterm) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_bnC : m.P (fun ω => b ω ∧ ¬ C ω) = 0 + 0 + 0 + 0
    + 0 + m.P (bHn b H C) + 0 + m.P (bnn b H C) :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and hb (m.ev_not hC)) (by lterm) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_HaC : m.P (fun ω => H ω ∧ (a ω ∧ C ω)) = m.P (aHC a H C) + 0 + 0 + 0
    + 0 + 0 + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and hH (m.ev_and ha hC)) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_HbC : m.P (fun ω => H ω ∧ (b ω ∧ C ω)) = 0 + 0 + 0 + 0
    + m.P (bHC b H C) + 0 + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and hH (m.ev_and hb hC)) (by lterm) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_M : m.P (M H C) = m.P (aHC a H C) + 0 + m.P (anC a H C) + m.P (ann a H C)
    + m.P (bHC b H C) + 0 + m.P (bnC b H C) + m.P (bnn b H C) :=
  decomp_eval m ha hb hH hC excl exh (m.ev_or (m.ev_and hH hC) (m.ev_not hH)) (by lterm)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_HM : m.P (fun ω => H ω ∧ M H C ω) = m.P (aHC a H C) + 0 + 0 + 0
    + m.P (bHC b H C) + 0 + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and hH (m.ev_or (m.ev_and hH hC) (m.ev_not hH)))
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_T : m.P (T H C) = 0 + m.P (aHn a H C) + m.P (anC a H C) + m.P (ann a H C)
    + 0 + m.P (bHn b H C) + m.P (bnC b H C) + m.P (bnn b H C) :=
  decomp_eval m ha hb hH hC excl exh (m.ev_or (m.ev_and hH (m.ev_not hC)) (m.ev_not hH))
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_HT : m.P (fun ω => H ω ∧ T H C ω) = 0 + m.P (aHn a H C) + 0 + 0
    + 0 + m.P (bHn b H C) + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh
    (m.ev_and hH (m.ev_or (m.ev_and hH (m.ev_not hC)) (m.ev_not hH)))
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

end Lines

theorem kdiv_lt_iff {x y z : K} (hy : 0 < y) : x / y < z ↔ x < z * y := by
  have e : x / y * y = x := by grind
  constructor
  · intro h; have := kmul_lt_mul_of_pos_right h hy; rw [e] at this; exact this
  · intro h
    have := kmul_lt_mul_of_pos_right h (kinv_pos hy)
    have k : z * y * y⁻¹ = z := by grind
    rw [k] at this; rw [kdiv_def]; exact this
theorem klt_div_iff {x y z : K} (hy : 0 < y) : z < x / y ↔ z * y < x := by
  have e : x / y * y = x := by grind
  constructor
  · intro h; have := kmul_lt_mul_of_pos_right h hy; rw [e] at this; exact this
  · intro h
    have := kmul_lt_mul_of_pos_right h (kinv_pos hy)
    have k : z * y * y⁻¹ = z := by grind
    rw [k] at this; rw [kdiv_def]; exact this
theorem kmul_eq_zero {x y : K} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    rcases Classical.em (x = 0) with z | z
    · exact Or.inl z
    · right; have : y = x⁻¹ * (x * y) := by grind
      rw [this, h]; grind
  · intro h; rcases h with z | z <;> rw [z] <;> grind


/-! ## Arithmetic, as statements about numbers of the field alone -/

theorem arithSub (q pb : K) (h : q + pb = 1) : pb = 1 - q := by grind

theorem zero_div' (x : K) : 0 / x = 0 := by grind

theorem cond_eq {Ω : Type} (Pr : Measure K Ω) {X D L : Ω → Prop} (e : ∀ ω, (X ω ∧ D ω) ↔ L ω) :
    Pr.cond X D = Pr.P L / Pr.P D := by
  unfold Measure.cond; rw [Pr.Pcongr e]

theorem cancel (x y t : K) (hy : y ≠ 0) (ht : t ≠ 0) : x * t / (y * t) = x / y := by
  have yt : y * t ≠ 0 := by
    intro e
    rcases kmul_eq_zero.mp e with z | z
    · exact hy z
    · exact ht z
  have k : x * t = (x / y) * (y * t) := by
    have k0 : x = (x / y) * y := by grind
    grind
  have k2 : (x / y) * (y * t) / (y * t) = x / y := by grind
  rw [k]; exact k2

theorem div_mul_self (x y : K) (hy : y ≠ 0) : x / y * y = x := by grind

theorem mul_div_assoc' (q u p : K) : q * (u / p) = u * (q / p) := by
  rw [kdiv_def, kdiv_def]; grind

/-- The four outcomes from the coin, the ball and independence as a product. -/
theorem arithRec (pH pC pnH hc hnc ch cnh nhc nhnc h c : K) (s1 : pH = hc + hnc)
    (s2 : pC = ch + cnh) (e1 : ch = hc) (e2 : cnh = nhc) (s3 : pnH = nhc + nhnc)
    (cc : pH + pnH = 1) (coin : pH = h) (ball : pC = c) (indep : hc = pH * pC) :
    hc = h*c ∧ hnc = h*(1-c) ∧ nhc = (1-h)*c ∧ nhnc = (1-h)*(1-c) ∧ pnH = 1-h := by
  subst coin; subst ball
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The two wakings have positive probability, at any coin below 1 and any urn. -/
theorem wakings_pos (h c : K) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    0 < h*c + (1-h) ∧ 0 < h*(1-c) + (1-h) := by
  have a : 0 ≤ h * c := kmul_nonneg (by grind) c0
  have b : 0 ≤ h * (1 - c) := kmul_nonneg (by grind) (by grind)
  exact ⟨by grind, by grind⟩

section Recording

variable {Ω : Type} (Pr : Measure K Ω) (H C : Ω → Prop) (hH : Pr.ev H) (hC : Pr.ev C)
  (h c : K) (coin : Pr.P H = h) (ball : Pr.P C = c)
  (indep : Pr.P (fun ω => H ω ∧ C ω) = Pr.P H * Pr.P C)
include hH hC coin ball indep

/-- The recording's values with a coin of any value `h` and an urn of any value `c`: the four
    outcomes and the two wakings. `[M]` takes place on `H ∧ C` and on `¬H`; `[T]` on `H ∧ ¬C` and
    on `¬H` (the justification of (8), with `h` for the half). -/
theorem rec_values :
    Pr.P (fun ω => H ω ∧ C ω) = h*c ∧ Pr.P (fun ω => H ω ∧ ¬ C ω) = h*(1-c) ∧
    Pr.P (fun ω => ¬ H ω ∧ C ω) = (1-h)*c ∧ Pr.P (fun ω => ¬ H ω ∧ ¬ C ω) = (1-h)*(1-c) ∧
    Pr.P (M H C) = h*c + (1-h) ∧ Pr.P (T H C) = h*(1-c) + (1-h) := by
  have s1 := Pr.split hH hC
  have s2 := Pr.split hC hH
  have e1 : Pr.P (fun ω => C ω ∧ H ω) = Pr.P (fun ω => H ω ∧ C ω) := Pr.Pcongr (fun ω => by grind)
  have e2 : Pr.P (fun ω => C ω ∧ ¬ H ω) = Pr.P (fun ω => ¬ H ω ∧ C ω) :=
    Pr.Pcongr (fun ω => by grind)
  have s3 := Pr.split (Pr.ev_not hH) hC
  have cc := Pr.compl hH
  obtain ⟨o1, o2, o3, o4, n⟩ := arithRec _ _ _ _ _ _ _ _ _ h c s1 s2 e1 e2 s3 cc coin ball indep
  have aM := Pr.add (Pr.ev_and hH hC) (Pr.ev_not hH) (by intro ω h; exact h.2 h.1.1)
  have aT := Pr.add (Pr.ev_and hH (Pr.ev_not hC)) (Pr.ev_not hH) (by intro ω h; exact h.2 h.1.1)
  refine ⟨o1, o2, o3, o4, ?_, ?_⟩
  · unfold M; rw [aM, o1, n]
  · unfold T; rw [aT, o2, n]

/-- The recording's conditional values of the four outcomes given each waking. -/
theorem rec_cells :
    Pr.cond (fun ω => H ω ∧ C ω) (M H C) = h*c/(h*c + (1-h)) ∧
    Pr.cond (fun ω => H ω ∧ ¬ C ω) (M H C) = 0 ∧
    Pr.cond (fun ω => ¬ H ω ∧ C ω) (M H C) = (1-h)*c/(h*c + (1-h)) ∧
    Pr.cond (fun ω => ¬ H ω ∧ ¬ C ω) (M H C) = (1-h)*(1-c)/(h*c + (1-h)) ∧
    Pr.cond (fun ω => H ω ∧ C ω) (T H C) = 0 ∧
    Pr.cond (fun ω => H ω ∧ ¬ C ω) (T H C) = h*(1-c)/(h*(1-c) + (1-h)) ∧
    Pr.cond (fun ω => ¬ H ω ∧ C ω) (T H C) = (1-h)*c/(h*(1-c) + (1-h)) ∧
    Pr.cond (fun ω => ¬ H ω ∧ ¬ C ω) (T H C) = (1-h)*(1-c)/(h*(1-c) + (1-h)) := by
  obtain ⟨o1, o2, o3, o4, dM, dT⟩ := rec_values Pr H C hH hC h c coin ball indep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cond_eq Pr (L := fun ω => H ω ∧ C ω) (fun ω => by simp only [M]; grind), o1, dM]
  · rw [cond_eq Pr (L := fun _ => False) (fun ω => by simp only [M]; grind), Pr.P_false]
    exact zero_div' _
  · rw [cond_eq Pr (L := fun ω => ¬ H ω ∧ C ω) (fun ω => by simp only [M]; grind), o3, dM]
  · rw [cond_eq Pr (L := fun ω => ¬ H ω ∧ ¬ C ω) (fun ω => by simp only [M]; grind), o4, dM]
  · rw [cond_eq Pr (L := fun _ => False) (fun ω => by simp only [T]; grind), Pr.P_false]
    exact zero_div' _
  · rw [cond_eq Pr (L := fun ω => H ω ∧ ¬ C ω) (fun ω => by simp only [T]; grind), o2, dT]
  · rw [cond_eq Pr (L := fun ω => ¬ H ω ∧ C ω) (fun ω => by simp only [T]; grind), o3, dT]
  · rw [cond_eq Pr (L := fun ω => ¬ H ω ∧ ¬ C ω) (fun ω => by simp only [T]; grind), o4, dT]

end Recording

/-! ## More sums over the eight lines (for footnote 6) -/

section Lines2

variable {Ω : Type} (m : Measure K Ω) {a b H C : Ω → Prop}
  (ha : m.ev a) (hb : m.ev b) (hH : m.ev H) (hC : m.ev C)
  (excl : ∀ ω, ¬ (a ω ∧ b ω)) (exh : ∀ ω, a ω ∨ b ω)
include ha hb hH hC excl exh

theorem P_Ma : m.P (fun ω => M H C ω ∧ a ω) = m.P (aHC a H C) + 0 + m.P (anC a H C)
    + m.P (ann a H C) + 0 + 0 + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh
    (m.ev_and (m.ev_or (m.ev_and hH hC) (m.ev_not hH)) ha)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_Ta : m.P (fun ω => T H C ω ∧ a ω) = 0 + m.P (aHn a H C) + m.P (anC a H C)
    + m.P (ann a H C) + 0 + 0 + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh
    (m.ev_and (m.ev_or (m.ev_and hH (m.ev_not hC)) (m.ev_not hH)) ha)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_nHa : m.P (fun ω => ¬ H ω ∧ a ω) = 0 + 0 + m.P (anC a H C)
    + m.P (ann a H C) + 0 + 0 + 0 + 0 :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and (m.ev_not hH) ha)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_Mb : m.P (fun ω => M H C ω ∧ b ω) = 0 + 0 + 0 + 0
    + m.P (bHC b H C) + 0 + m.P (bnC b H C) + m.P (bnn b H C) :=
  decomp_eval m ha hb hH hC excl exh
    (m.ev_and (m.ev_or (m.ev_and hH hC) (m.ev_not hH)) hb)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_Tb : m.P (fun ω => T H C ω ∧ b ω) = 0 + 0 + 0 + 0
    + 0 + m.P (bHn b H C) + m.P (bnC b H C) + m.P (bnn b H C) :=
  decomp_eval m ha hb hH hC excl exh
    (m.ev_and (m.ev_or (m.ev_and hH (m.ev_not hC)) (m.ev_not hH)) hb)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

theorem P_nHb : m.P (fun ω => ¬ H ω ∧ b ω) = 0 + 0 + 0 + 0
    + 0 + 0 + m.P (bnC b H C) + m.P (bnn b H C) :=
  decomp_eval m ha hb hH hC excl exh (m.ev_and (m.ev_not hH) hb)
    (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm) (by lterm)

end Lines2

/-! ## Arithmetic for part 2 -/

/-- `A'` of (11'): your probability of the cell `a` divided by the recording's of `[M]`. -/
def Ap (q h c : K) : K := q / (h*c + (1-h))
/-- `B'` of (11'): your probability of the cell `b` divided by the recording's of `[T]`. -/
def Bp (q h c : K) : K := (1-q) / (h*(1-c) + (1-h))

theorem AB_pos (q h c : K) (hq0 : 0 < q) (hq1 : q < 1) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 ≤ c)
    (c1 : c ≤ 1) : 0 < Ap q h c ∧ 0 < Bp q h c := by
  obtain ⟨p1, p2⟩ := wakings_pos h c h0 h1 c0 c1
  exact ⟨pos_div _ _ hq0 p1, pos_div _ _ (by grind) p2⟩

/-- The six lines sum to 1: `Pr([M]) · A' + Pr([T]) · B' = π(a) + π(b) = 1`. -/
theorem AB_sum (q h c : K) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    (h*c + (1-h)) * Ap q h c + (h*(1-c) + (1-h)) * Bp q h c = 1 := by
  obtain ⟨p1, p2⟩ := wakings_pos h c h0 h1 c0 c1
  have e1 := div_mul_self q (h*c + (1-h)) (by grind)
  have e2 := div_mul_self (1-q) (h*(1-c) + (1-h)) (by grind)
  unfold Ap Bp
  grind

theorem den_pos (h A B : K) (h0 : 0 < h) (h1 : h < 1) (Apos : 0 < A) (Bpos : 0 < B) :
    0 < h*A + (1-h)*(A+B) ∧ 0 < h*B + (1-h)*(A+B) := by
  have a := kmul_pos h0 Apos
  have b := kmul_pos h0 Bpos
  have d : 0 < (1-h)*(A+B) := kmul_pos (by grind) (by grind)
  exact ⟨by grind, by grind⟩

theorem arith11C (hc pC x1 x3 x5 x7 h c A B : K)
    (sHC : hc = x1 + 0 + 0 + 0 + x5 + 0 + 0 + 0) (sC : pC = x1 + 0 + x3 + 0 + x5 + 0 + x7 + 0)
    (l1 : x1 = h*c*A) (l3 : x3 = (1-h)*c*A) (l5 : x5 = 0) (l7 : x7 = (1-h)*c*B)
    (c0 : 0 < c) (den : h*A + (1-h)*(A+B) ≠ 0) :
    hc / pC = h*A / (h*A + (1-h)*(A+B)) := by
  have e1 : hc = (h*A) * c := by grind
  have e2 : pC = (h*A + (1-h)*(A+B)) * c := by grind
  rw [e1, e2]; exact cancel _ _ c den (by grind)

theorem arith11N (hnc pnC x2 x4 x6 x8 h c A B : K)
    (sHnC : hnc = 0 + x2 + 0 + 0 + 0 + x6 + 0 + 0)
    (snC : pnC = 0 + x2 + 0 + x4 + 0 + x6 + 0 + x8)
    (l2 : x2 = 0) (l4 : x4 = (1-h)*(1-c)*A) (l6 : x6 = h*(1-c)*B) (l8 : x8 = (1-h)*(1-c)*B)
    (c1 : c < 1) (den : h*B + (1-h)*(A+B) ≠ 0) :
    hnc / pnC = h*B / (h*B + (1-h)*(A+B)) := by
  have e1 : hnc = (h*B) * (1-c) := by grind
  have e2 : pnC = (h*B + (1-h)*(A+B)) * (1-c) := by grind
  rw [e1, e2]; exact cancel _ _ (1-c) den (by grind)

theorem cross (x y d1 d2 : K) (n1 : d1 ≠ 0) (n2 : d2 ≠ 0) (e : x / d1 = y / d2) :
    x * d2 = y * d1 := by
  have a := div_mul_self x d1 n1
  have b := div_mul_self y d2 n2
  rw [e] at a
  generalize y / d2 = v at *
  grind

/-- The two conditionals of (11') are equal iff `A' = B'`. -/
theorem arith12p (h A B : K) (h0 : 0 < h) (h1 : h < 1) (Apos : 0 < A) (Bpos : 0 < B) :
    h*A / (h*A + (1-h)*(A+B)) = h*B / (h*B + (1-h)*(A+B)) ↔ A = B := by
  obtain ⟨d1, d2⟩ := den_pos h A B h0 h1 Apos Bpos
  constructor
  · intro e
    have k := cross _ _ _ _ (by grind) (by grind) e
    have f : h * ((1-h) * ((A+B) * (A-B))) = 0 := by grind
    rcases kmul_eq_zero.mp f with z | z
    · grind
    rcases kmul_eq_zero.mp z with z | z
    · grind
    rcases kmul_eq_zero.mp z with z | z <;> grind
  · intro e; subst e; rfl

theorem eq_div (x y d : K) (hd : d ≠ 0) (e : x * d = y) : x = y / d := by
  have k := div_mul_self y d hd
  rw [← e] at k
  have f : (x * d / d - x) * d = 0 := by grind
  rcases kmul_eq_zero.mp f with z | z
  · rw [← e]; grind
  · exact absurd z hd

/-- With `A' = B'`, the common value of (11') is `h/(2 - h)`. -/
theorem arithValue (h A : K) (h0 : 0 < h) (h1 : h < 1) (u : A * (2-h) = 1) :
    h*A / (h*A + (1-h)*(A+A)) = h / (2-h) := by
  have An : A ≠ 0 := by intro z; rw [z] at u; grind
  have e : h*A + (1-h)*(A+A) = (2-h) * A := by grind
  rw [e]; exact cancel _ _ A (by grind) An

theorem arithSmaller (b : K) (h0 : 0 < b) (h1 : b < 1) : b/(2-b) < b := by
  have p : (0:K) < 2 - b := by grind
  rw [kdiv_lt_iff p]
  have : 0 < b * (1 - b) := kmul_pos h0 (by grind)
  grind

theorem arithH (pH x1 x2 x5 x6 h c A : K) (s : pH = x1 + x2 + 0 + 0 + x5 + x6 + 0 + 0)
    (l1 : x1 = h*c*A) (l2 : x2 = 0) (l5 : x5 = 0) (l6 : x6 = h*(1-c)*A) (h1 : h < 1)
    (u : A * (2-h) = 1) : pH = h / (2-h) := by
  apply eq_div _ _ _ (by grind)
  have e : pH = h * A := by grind
  rw [e]; grind

theorem arithQ (q h c A : K) (pm : h*c + (1-h) ≠ 0) (hA : A = q / (h*c + (1-h)))
    (h1 : h < 1) (u : A * (2-h) = 1) : q = (h*c + (1-h)) / (2-h) := by
  have k := div_mul_self q (h*c + (1-h)) pm
  rw [← hA] at k
  apply eq_div _ _ _ (by grind)
  rw [← k]; grind

/-- From `A' = B'` and the sum of the lines: `A' · (2 - h) = 1`. -/
theorem arithU (h c A B : K) (e : A = B) (s : (h*c + (1-h)) * A + (h*(1-c) + (1-h)) * B = 1) :
    A * (2-h) = 1 := by subst e; grind

/-- The algebraic converse, as arithmetic: if your answer `x` is `h/(2 - h)` for the recording's
    coin `h`, `0 < h < 1`, then `0 < x < 1` and `h = 2 · x/(1 + x)`. -/
theorem converse_arith (h x : K) (h0 : 0 < h) (h1 : h < 1) (e : x = h / (2-h)) :
    0 < x ∧ x < 1 ∧ h = 2*x / (1+x) := by
  have p : (0:K) < 2 - h := by grind
  have k := div_mul_self h (2-h) (by grind)
  rw [← e] at k
  have x0 : 0 < x := by rw [e]; exact pos_div _ _ h0 p
  have xs : x < h := by rw [e]; exact arithSmaller h h0 h1
  refine ⟨x0, by grind, ?_⟩
  apply eq_div _ _ _ (by grind)
  grind

/-! ## Section 6, part 2: any coin and any urn -/

section Part2

variable {Ω Ω' : Type} (Pr : Measure K Ω) (H C : Ω → Prop) (hH : Pr.ev H) (hC : Pr.ev C)
  (h c : K) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 ≤ c) (c1 : c ≤ 1)
  (coin : Pr.P H = h) (ball : Pr.P C = c)
  (indep : Pr.P (fun ω => H ω ∧ C ω) = Pr.P H * Pr.P C)
  (π : Measure K Ω') (H' C' a b : Ω' → Prop)
  (hH' : π.ev H') (hC' : π.ev C') (ha : π.ev a) (hb : π.ev b)
  (excl : ∀ ω, ¬ (a ω ∧ b ω)) (exh : ∀ ω, a ω ∨ b ω)
  (q : K) (hq0 : 0 < q) (hq1 : q < 1) (qa : π.P a = q)
  (con1 : π.cond (fun ω => H' ω ∧ C' ω) a = Pr.cond (fun ω => H ω ∧ C ω) (M H C))
  (con2 : π.cond (fun ω => H' ω ∧ ¬ C' ω) a = Pr.cond (fun ω => H ω ∧ ¬ C ω) (M H C))
  (con3 : π.cond (fun ω => ¬ H' ω ∧ C' ω) a = Pr.cond (fun ω => ¬ H ω ∧ C ω) (M H C))
  (con4 : π.cond (fun ω => ¬ H' ω ∧ ¬ C' ω) a = Pr.cond (fun ω => ¬ H ω ∧ ¬ C ω) (M H C))
  (con5 : π.cond (fun ω => H' ω ∧ C' ω) b = Pr.cond (fun ω => H ω ∧ C ω) (T H C))
  (con6 : π.cond (fun ω => H' ω ∧ ¬ C' ω) b = Pr.cond (fun ω => H ω ∧ ¬ C ω) (T H C))
  (con7 : π.cond (fun ω => ¬ H' ω ∧ C' ω) b = Pr.cond (fun ω => ¬ H ω ∧ C ω) (T H C))
  (con8 : π.cond (fun ω => ¬ H' ω ∧ ¬ C' ω) b = Pr.cond (fun ω => ¬ H ω ∧ ¬ C ω) (T H C))
include hH hC h0 h1 c0 c1 coin ball indep hH' hC' ha hb excl exh hq0 hq1 qa con1 con2 con3 con4
  con5 con6 con7 con8

omit hH' hC' h0 c0 c1 in
/-- The justification of (11'): "By the construction, each outcome of `[M]` has under `a` its
    value in `Pr` multiplied by `A'`, and each outcome of `[T]` has under `b` its value multiplied
    by `B'`." The eight lines of your measure, at any coin `h` and any urn `c`.
    Choice (here and below): `H'`, `C'` are the events `H`, `C` in your measure; the
    construction `π(X | a) = Pr(X | [M])`, `π(X | b) = Pr(X | [T])` is assumed at the four outcomes
    `X` (every event of the recording's algebra is a union of them); `a`, `b` are exclusive and
    exhaustive as sets; `q = π(a)`, `0 < q < 1`. -/
theorem lines_h :
    π.P (aHC a H' C') = h*c * Ap q h c ∧ π.P (aHn a H' C') = 0 ∧
    π.P (anC a H' C') = (1-h)*c * Ap q h c ∧ π.P (ann a H' C') = (1-h)*(1-c) * Ap q h c ∧
    π.P (bHC b H' C') = 0 ∧ π.P (bHn b H' C') = h*(1-c) * Bp q h c ∧
    π.P (bnC b H' C') = (1-h)*c * Bp q h c ∧ π.P (bnn b H' C') = (1-h)*(1-c) * Bp q h c := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := rec_cells Pr H C hH hC h c coin ball indep
  have sum := π.part_sum ha hb excl exh
  have qb : π.P b = 1 - q := by rw [qa] at sum; exact (arithSub _ _ sum)
  have q0 : q ≠ 0 := by grind
  have q1 : 1 - q ≠ 0 := by grind
  unfold Ap Bp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [π.line_from_cond qa q0 (con1.trans v1) (fun ω => by simp only [aHC]; grind)]
    exact mul_div_assoc' _ _ _
  · rw [π.line_from_cond qa q0 (con2.trans v2) (fun ω => by simp only [aHn]; grind)]; grind
  · rw [π.line_from_cond qa q0 (con3.trans v3) (fun ω => by simp only [anC]; grind)]
    exact mul_div_assoc' _ _ _
  · rw [π.line_from_cond qa q0 (con4.trans v4) (fun ω => by simp only [ann]; grind)]
    exact mul_div_assoc' _ _ _
  · rw [π.line_from_cond qb q1 (con5.trans v5) (fun ω => by simp only [bHC]; grind)]; grind
  · rw [π.line_from_cond qb q1 (con6.trans v6) (fun ω => by simp only [bHn]; grind)]
    exact mul_div_assoc' _ _ _
  · rw [π.line_from_cond qb q1 (con7.trans v7) (fun ω => by simp only [bnC]; grind)]
    exact mul_div_assoc' _ _ _
  · rw [π.line_from_cond qb q1 (con8.trans v8) (fun ω => by simp only [bnn]; grind)]
    exact mul_div_assoc' _ _ _

/-- **(11')**, first half, section 6:
    ```
    \pi(H\mid C)=\frac{h\cdot A'}{h\cdot A'+(1-h)\cdot(A'+B')}
    ```
    with `A' = π(a)/Pr([M])` and `B' = π(b)/Pr([T])`. It has a value when the urn has a Monday
    ball, `0 < c`; the urn with Monday balls only, `c = 1`, is included. -/
theorem display11p_C (hc : 0 < c) :
    π.cond H' C' = h * Ap q h c / (h * Ap q h c + (1-h) * (Ap q h c + Bp q h c)) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lines_h Pr H C hH hC h c h1 coin ball indep π
    H' C' a b ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8
  obtain ⟨Apos, Bpos⟩ := AB_pos q h c hq0 hq1 h0 h1 c0 c1
  obtain ⟨d1, d2⟩ := den_pos h _ _ h0 h1 Apos Bpos
  unfold Measure.cond
  exact arith11C _ _ _ _ _ _ h c _ _ (P_HC π ha hb hH' hC' excl exh)
    (P_C π ha hb hH' hC' excl exh) l1 l3 l5 l7 hc (by grind)

/-- **(11')**, second half, section 6:
    ```
    \pi(H\mid\lnot C)=\frac{h\cdot B'}{h\cdot B'+(1-h)\cdot(A'+B')}
    ```
    It has a value when the urn has a Tuesday ball, `c < 1`; the urn with Tuesday balls only,
    `c = 0`, is included. -/
theorem display11p_nC (hc : c < 1) :
    π.cond H' (fun ω => ¬ C' ω)
      = h * Bp q h c / (h * Bp q h c + (1-h) * (Ap q h c + Bp q h c)) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lines_h Pr H C hH hC h c h1 coin ball indep π
    H' C' a b ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8
  obtain ⟨Apos, Bpos⟩ := AB_pos q h c hq0 hq1 h0 h1 c0 c1
  obtain ⟨d1, d2⟩ := den_pos h _ _ h0 h1 Apos Bpos
  unfold Measure.cond
  exact arith11N _ _ _ _ _ _ h c _ _ (P_HnC π ha hb hH' hC' excl exh)
    (P_nC π ha hb hH' hC' excl exh) l2 l4 l6 l8 hc (by grind)

/-- The justification of (12'), first sentence: "As in (12), the two conditionals of (11') are
    equal iff `A' = B'`." -/
theorem display12p_iff (hc0 : 0 < c) (hc1 : c < 1) :
    π.cond H' C' = π.cond H' (fun ω => ¬ C' ω) ↔ Ap q h c = Bp q h c := by
  rw [display11p_C Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b hH' hC' ha hb excl
      exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hc0,
    display11p_nC Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b hH' hC' ha hb excl
      exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hc1]
  obtain ⟨Apos, Bpos⟩ := AB_pos q h c hq0 hq1 h0 h1 c0 c1
  exact arith12p h _ _ h0 h1 Apos Bpos

/-- With `A' = B'`, at any urn, the ends included: heads has `h/(2 - h)` in your measure, which is
    less than `h`; it has that value given a Monday ball wherever the urn has one, and given a
    Tuesday ball wherever the urn has one; and `π(a) = Pr([M])/(2 - h)`. At the fair coin that is
    `π(a) = (1 + c)/3`, the sentence after (12). -/
theorem from_AB (hAB : Ap q h c = Bp q h c) :
    π.P H' = h / (2-h) ∧ π.P H' < h ∧ (0 < c → π.cond H' C' = h / (2-h)) ∧
    (c < 1 → π.cond H' (fun ω => ¬ C' ω) = h / (2-h)) ∧ π.P a = (h*c + (1-h)) / (2-h) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lines_h Pr H C hH hC h c h1 coin ball indep π
    H' C' a b ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8
  obtain ⟨p1, p2⟩ := wakings_pos h c h0 h1 c0 c1
  have u := arithU h c _ _ hAB (AB_sum q h c h0 h1 c0 c1)
  rw [← hAB] at l6
  have pH := arithH _ _ _ _ _ h c _ (P_H π ha hb hH' hC' excl exh) l1 l2 l5 l6 h1 u
  refine ⟨pH, ?_, ?_, ?_, ?_⟩
  · rw [pH]; exact arithSmaller h h0 h1
  · intro hc
    rw [display11p_C Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b hH' hC' ha hb excl
      exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hc, ← hAB]
    exact arithValue h _ h0 h1 u
  · intro hc
    rw [display11p_nC Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b hH' hC' ha hb excl
      exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hc, ← hAB]
    exact arithValue h _ h0 h1 u
  · rw [qa]; exact arithQ q h c _ (by grind) rfl h1 u

/-- **(12')**, section 6:
    ```
    \text{if }\ \prany(H)=h,\ \text{ then }\ \pi(H\mid C)=\pi(H\mid\lnot C)=\frac{h}{2-h}
    \ \text{ and }\ \pi(H)=\frac{h}{2-h}<h
    ```
    Choice: "By the swap they are equal" is the hypothesis `π(H | C) = π(H | ¬C)`; the urn has
    balls of both kinds, `0 < c < 1`, so that both conditionals have values. This is item 2 of the
    statement of the algebraic proof, and item 3: `Pr(H) > π(H)`. -/
theorem display12p (hc0 : 0 < c) (hc1 : c < 1)
    (swap : π.cond H' C' = π.cond H' (fun ω => ¬ C' ω)) :
    π.cond H' C' = h / (2-h) ∧ π.cond H' (fun ω => ¬ C' ω) = h / (2-h) ∧
    π.P H' = h / (2-h) ∧ π.P H' < Pr.P H := by
  have hAB := (display12p_iff Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b hH' hC'
    ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hc0 hc1).mp swap
  obtain ⟨pH, lt, vC, vN, _⟩ := from_AB Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b
    hH' hC' ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hAB
  exact ⟨vC hc0, vN hc1, pH, by rw [coin]; exact lt⟩

/-- **The algebraic converse** (the statement of the algebraic proof): "If your answer ... is
    correct and equals `x`, ... i.e., `π(H) = x`, then `Pr(H) = 2 · x/(1 + x)`." And `0 < x < 1`. -/
theorem algebraic_converse (hc0 : 0 < c) (hc1 : c < 1)
    (swap : π.cond H' C' = π.cond H' (fun ω => ¬ C' ω)) (x : K) (hx : π.P H' = x) :
    Pr.P H = 2*x / (1+x) ∧ 0 < x ∧ x < 1 := by
  obtain ⟨_, _, pH, _⟩ := display12p Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b
    hH' hC' ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hc0 hc1 swap
  obtain ⟨x0, x1, e⟩ := converse_arith h x h0 h1 (hx.symm.trans pH)
  exact ⟨by rw [coin]; exact e, x0, x1⟩

/-- **Monday balls only**, `c = 1` (section 6: "With `c = 1` or `c = 0` all the balls are of one
    kind. Then only one of `π(H | C)` and `π(H | ¬C)` is defined, and `π(H)` is equal to it").
    `π(C) = 1`, `π(¬C) = 0`, and `π(H) = π(H | C)`, which is the value of (11'). With the lemma's
    `A' = B'` carried to this end, as the paper does ("the values given `C` are those of the case
    with Monday balls only"), the value is `h/(2 - h)`: at the fair coin, a third. -/
theorem end_monday_only (e : c = 1) :
    π.P C' = 1 ∧ π.P (fun ω => ¬ C' ω) = 0 ∧ π.P H' = π.cond H' C' ∧
    (Ap q h c = Bp q h c → π.cond H' C' = h / (2-h)) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lines_h Pr H C hH hC h c h1 coin ball indep π
    H' C' a b ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8
  have s := AB_sum q h c h0 h1 c0 c1
  have pC := P_C π ha hb hH' hC' excl exh
  have pN := P_nC π ha hb hH' hC' excl exh
  have pHC := P_HC π ha hb hH' hC' excl exh
  have pH := P_H π ha hb hH' hC' excl exh
  have c1' : π.P C' = 1 := by rw [pC, l1, l3, l5, l7]; rw [e] at s ⊢; grind
  refine ⟨c1', ?_, ?_, ?_⟩
  · rw [pN, l2, l4, l6, l8, e]; grind
  · unfold Measure.cond
    rw [c1', pH, pHC, l2, l6, e]; grind
  · intro hAB
    exact (from_AB Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b hH' hC' ha hb excl
      exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hAB).2.2.1 (by grind)

/-- **Tuesday balls only**, `c = 0`: the same with the tags swapped. -/
theorem end_tuesday_only (e : c = 0) :
    π.P (fun ω => ¬ C' ω) = 1 ∧ π.P C' = 0 ∧ π.P H' = π.cond H' (fun ω => ¬ C' ω) ∧
    (Ap q h c = Bp q h c → π.cond H' (fun ω => ¬ C' ω) = h / (2-h)) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lines_h Pr H C hH hC h c h1 coin ball indep π
    H' C' a b ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8
  have s := AB_sum q h c h0 h1 c0 c1
  have pC := P_C π ha hb hH' hC' excl exh
  have pN := P_nC π ha hb hH' hC' excl exh
  have pHN := P_HnC π ha hb hH' hC' excl exh
  have pH := P_H π ha hb hH' hC' excl exh
  have n1 : π.P (fun ω => ¬ C' ω) = 1 := by rw [pN, l2, l4, l6, l8]; rw [e] at s ⊢; grind
  refine ⟨n1, ?_, ?_, ?_⟩
  · rw [pC, l1, l3, l5, l7, e]; grind
  · unfold Measure.cond
    rw [n1, pH, pHN, l1, l5, e]; grind
  · intro hAB
    exact (from_AB Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b hH' hC' ha hb excl
      exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hAB).2.2.2.1 (by grind)

end Part2

/-! ## The statement of the algebraic proof, item 1, and footnote 6 of section 1.3 -/

theorem third_is_a_case : (1/2 : K) / (2 - 1/2) = 1/3 := by grind

theorem arithOne (x1 x2 x3 x4 q s : K) (sa : q = x1 + x2 + x3 + x4 + 0 + 0 + 0 + 0)
    (l2 : x2 = 0) (sm : s = x1 + 0 + x3 + x4 + 0 + 0 + 0 + 0) (q0 : q ≠ 0) : s / q = 1 := by
  have e : s = q := by grind
  rw [e]; grind

theorem arithOneB (x5 x6 x7 x8 q s : K) (sb : q = 0 + 0 + 0 + 0 + x5 + x6 + x7 + x8)
    (l5 : x5 = 0) (sm : s = 0 + 0 + 0 + 0 + 0 + x6 + x7 + x8) (q0 : q ≠ 0) : s / q = 1 := by
  have e : s = q := by grind
  rw [e]; grind

theorem arithNotH (u p q : K) (p0 : p ≠ 0) (q0 : q ≠ 0) : u * (q / p) / q = u / p := by
  rw [mul_div_assoc' u q p]
  have k := cancel (q / p) 1 q (by grind) q0
  have e1 : u * (q / p) = (u / p) * q := by rw [kdiv_def, kdiv_def]; grind
  have e2 : (u / p) * q / (1 * q) = (u / p) / 1 := cancel (u / p) 1 q (by grind) q0
  rw [mul_div_assoc' q u p] at *
  rw [e1]
  have e3 : (1:K) * q = q := by grind
  rw [e3] at e2; rw [e2]; grind

section Footnote6

variable {Ω Ω' : Type} (Pr : Measure K Ω) (H C : Ω → Prop) (hH : Pr.ev H) (hC : Pr.ev C)
  (h c : K) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 ≤ c) (c1 : c ≤ 1)
  (coin : Pr.P H = h) (ball : Pr.P C = c)
  (indep : Pr.P (fun ω => H ω ∧ C ω) = Pr.P H * Pr.P C)
  (π : Measure K Ω') (H' C' a b : Ω' → Prop)
  (hH' : π.ev H') (hC' : π.ev C') (ha : π.ev a) (hb : π.ev b)
  (excl : ∀ ω, ¬ (a ω ∧ b ω)) (exh : ∀ ω, a ω ∨ b ω)
  (q : K) (hq0 : 0 < q) (hq1 : q < 1) (qa : π.P a = q)
  (con1 : π.cond (fun ω => H' ω ∧ C' ω) a = Pr.cond (fun ω => H ω ∧ C ω) (M H C))
  (con2 : π.cond (fun ω => H' ω ∧ ¬ C' ω) a = Pr.cond (fun ω => H ω ∧ ¬ C ω) (M H C))
  (con3 : π.cond (fun ω => ¬ H' ω ∧ C' ω) a = Pr.cond (fun ω => ¬ H ω ∧ C ω) (M H C))
  (con4 : π.cond (fun ω => ¬ H' ω ∧ ¬ C' ω) a = Pr.cond (fun ω => ¬ H ω ∧ ¬ C ω) (M H C))
  (con5 : π.cond (fun ω => H' ω ∧ C' ω) b = Pr.cond (fun ω => H ω ∧ C ω) (T H C))
  (con6 : π.cond (fun ω => H' ω ∧ ¬ C' ω) b = Pr.cond (fun ω => H ω ∧ ¬ C ω) (T H C))
  (con7 : π.cond (fun ω => ¬ H' ω ∧ C' ω) b = Pr.cond (fun ω => ¬ H ω ∧ C ω) (T H C))
  (con8 : π.cond (fun ω => ¬ H' ω ∧ ¬ C' ω) b = Pr.cond (fun ω => ¬ H ω ∧ ¬ C ω) (T H C))
include hH hC h0 h1 c0 c1 coin ball indep hH' hC' ha hb excl exh hq0 hq1 qa con1 con2 con3 con4
  con5 con6 con7 con8

/-- **Item 1** of the statement of the algebraic proof, and (13): "If `Pr(H) = 1/2`, then
    `π(H | C) = π(H | ¬C) = 1/3` and `π(H) = 1/3`", at any urn with balls of both kinds. It is
    (12') at `h = 1/2`. -/
theorem part1_is_a_case (fair : h = 1/2) (hc0 : 0 < c) (hc1 : c < 1)
    (swap : π.cond H' C' = π.cond H' (fun ω => ¬ C' ω)) :
    π.cond H' C' = 1/3 ∧ π.cond H' (fun ω => ¬ C' ω) = 1/3 ∧ π.P H' = 1/3 ∧
    π.P a = (1+c)/3 := by
  obtain ⟨vC, vN, pH, _⟩ := display12p Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b
    hH' hC' ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hc0 hc1 swap
  have hAB := (display12p_iff Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b hH' hC'
    ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hc0 hc1).mp swap
  have pa := (from_AB Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b
    hH' hC' ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hAB).2.2.2.2
  have t : h / (2-h) = 1/3 := by rw [fair]; exact third_is_a_case
  refine ⟨vC.trans t, vN.trans t, pH.trans t, ?_⟩
  rw [pa, fair]; grind

/-- **Footnote 6**, section 1.3: "In conditional probabilities: given `a`, `[M]` has 1, and given
    `b`, `[T]` has 1. The conjunction `a ∧ b` has 0, while `[M] ∧ [T]` is `¬H` ... Given `a`, `[T]`
    takes place iff `¬H`, so `π([T] | a) = π(¬H | a)` ... Likewise `π([M] | b) = π(¬H | b)`."
    At any coin and any urn; the two values are `Pr(¬H | [M])` and `Pr(¬H | [T])`. -/
theorem footnote6 :
    π.cond (M H' C') a = 1 ∧ π.cond (T H' C') b = 1 ∧ π.P (fun ω => a ω ∧ b ω) = 0 ∧
    (∀ ω, (M H' C' ω ∧ T H' C' ω) ↔ ¬ H' ω) ∧
    π.cond (T H' C') a = π.cond (fun ω => ¬ H' ω) a ∧
    π.cond (M H' C') b = π.cond (fun ω => ¬ H' ω) b ∧
    π.cond (fun ω => ¬ H' ω) a = (1-h) / (h*c + (1-h)) ∧
    π.cond (fun ω => ¬ H' ω) b = (1-h) / (h*(1-c) + (1-h)) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lines_h Pr H C hH hC h c h1 coin ball indep π
    H' C' a b ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8
  obtain ⟨p1, p2⟩ := wakings_pos h c h0 h1 c0 c1
  have sum := π.part_sum ha hb excl exh
  have qb : π.P b = 1 - q := by rw [qa] at sum; exact (arithSub _ _ sum)
  have q0 : q ≠ 0 := by grind
  have q1 : 1 - q ≠ 0 := by grind
  have pa := P_a π ha hb hH' hC' excl exh
  have pb := P_b π ha hb hH' hC' excl exh
  have pMa := P_Ma π ha hb hH' hC' excl exh
  have pTa := P_Ta π ha hb hH' hC' excl exh
  have pNa := P_nHa π ha hb hH' hC' excl exh
  have pMb := P_Mb π ha hb hH' hC' excl exh
  have pTb := P_Tb π ha hb hH' hC' excl exh
  have pNb := P_nHb π ha hb hH' hC' excl exh
  rw [qa] at pa; rw [qb] at pb
  have eTa : π.P (fun ω => T H' C' ω ∧ a ω) = π.P (fun ω => ¬ H' ω ∧ a ω) := by
    rw [pTa, pNa, l2]
  have eMb : π.P (fun ω => M H' C' ω ∧ b ω) = π.P (fun ω => ¬ H' ω ∧ b ω) := by
    rw [pMb, pNb, l5]
  refine ⟨?_, ?_, π.part_and excl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Measure.cond; rw [qa]; exact arithOne _ _ _ _ _ _ pa l2 pMa q0
  · unfold Measure.cond; rw [qb]; exact arithOneB _ _ _ _ _ _ pb l5 pTb q1
  · intro ω; simp only [M, T]; grind
  · unfold Measure.cond; rw [eTa]
  · unfold Measure.cond; rw [eMb]
  · unfold Measure.cond
    have e : π.P (fun ω => ¬ H' ω ∧ a ω) = (1-h) * Ap q h c := by rw [pNa, l3, l4]; grind
    rw [e, qa]; unfold Ap; exact arithNotH _ _ _ (by grind) q0
  · unfold Measure.cond
    have e : π.P (fun ω => ¬ H' ω ∧ b ω) = (1-h) * Bp q h c := by rw [pNb, l7, l8]; grind
    rw [e, qb]; unfold Bp; exact arithNotH _ _ _ (by grind) q1

/-- Footnote 6 with the fair coin and the fair urn: "`π([T] | a) = π(¬H | a) = 2/3`, by (3) below.
    Likewise `π([M] | b) = π(¬H | b) = 2/3`." -/
theorem footnote6_fair (fh : h = 1/2) (fc : c = 1/2) :
    π.cond (T H' C') a = 2/3 ∧ π.cond (M H' C') b = 2/3 := by
  obtain ⟨_, _, _, _, e1, e2, v1, v2⟩ := footnote6 Pr H C hH hC h c h0 h1 c0 c1 coin ball indep
    π H' C' a b hH' hC' ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8
  rw [e1, e2, v1, v2, fh, fc]; exact ⟨by grind, by grind⟩

/-- Footnote 6: "`[M] ∧ [T]` is `¬H`, whose value is strictly between 0 and 1." With the proved
    value of heads it is `1 - h/(2 - h)`. -/
theorem footnote6_tails (hAB : Ap q h c = Bp q h c) :
    π.P (fun ω => ¬ H' ω) = 1 - h / (2-h) ∧ 0 < π.P (fun ω => ¬ H' ω) ∧
    π.P (fun ω => ¬ H' ω) < 1 := by
  obtain ⟨pH, lt, _⟩ := from_AB Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b
    hH' hC' ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hAB
  have cc := π.compl hH'
  have p : 0 < h / (2-h) := pos_div _ _ h0 (by grind)
  rw [pH] at cc lt
  refine ⟨by grind, by grind, by grind⟩

end Footnote6

/-! ## The display after (13): the two sides add up to a third at any urn -/

/-- Section 6, after (13):
    ```
    \pi(H)=\frac{1+c}{3}\cdot\frac{c}{1+c}+\frac{2-c}{3}\cdot\frac{1-c}{2-c}
          =\frac{c}{3}+\frac{1-c}{3}=\third
    ``` -/
theorem display_after_13 (c : K) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    (1+c)/3 * (c/(1+c)) + (2-c)/3 * ((1-c)/(2-c)) = c/3 + (1-c)/3 ∧ c/3 + (1-c)/3 = 1/3 := by
  have e1 : (1+c)/3 * (c/(1+c)) = c/3 := by
    have k := div_mul_self c (1+c) (by grind)
    have : (1+c)/3 * (c/(1+c)) = (c/(1+c) * (1+c)) / 3 := by grind
    rw [this, k]
  have e2 : (2-c)/3 * ((1-c)/(2-c)) = (1-c)/3 := by
    have k := div_mul_self (1-c) (2-c) (by grind)
    have : (2-c)/3 * ((1-c)/(2-c)) = ((1-c)/(2-c) * (2-c)) / 3 := by grind
    rw [this, k]
  exact ⟨by rw [e1, e2], by grind⟩

/-! ## The algebraic converse in use (sections 6, 7.1, 7.2) -/

/-- Every answer has its coin: for any `x` strictly between 0 and 1, the coin `2 · x/(1 + x)` is
    strictly between 0 and 1, it gives the answer `x`, and it is greater than `x` (item 3). -/
theorem converse_back (x : K) (x0 : 0 < x) (x1 : x < 1) :
    0 < 2*x / (1+x) ∧ 2*x / (1+x) < 1 ∧ (2*x / (1+x)) / (2 - 2*x / (1+x)) = x ∧
    x < 2*x / (1+x) := by
  have p : (0:K) < 1 + x := by grind
  have k := div_mul_self (2*x) (1+x) (by grind)
  generalize 2*x / (1+x) = g at *
  have g0 : 0 < g := by
    rcases Classical.em (0 < g) with z | z
    · exact z
    · have : 0 ≤ (-g) * (1+x) := kmul_nonneg (by grind) (by grind)
      grind
  have xg : x < g := by
    rcases Classical.em (x < g) with z | z
    · exact z
    · have a : 0 ≤ (x - g) * (1+x) := kmul_nonneg (by grind) (by grind)
      have b : 0 < x * (1 - x) := kmul_pos x0 (by grind)
      grind
  have g1 : g < 1 := by
    rcases Classical.em (g < 1) with z | z
    · exact z
    · have : 0 ≤ (g - 1) * (1+x) := kmul_nonneg (by grind) (by grind)
      grind
  refine ⟨g0, g1, ?_, xg⟩
  symm; apply eq_div _ _ _ (by grind); grind

/-- One coin, one answer; and two answers, two coins. "By the algebraic converse, any other answer
    is correct only with another coin." -/
theorem two_answers_two_coins (x x' : K) (x0 : 0 < x) (x1 : x < 1) (y0 : 0 < x') (y1 : x' < 1)
    (e : 2*x / (1+x) = 2*x' / (1+x')) : x = x' := by
  have k := cross _ _ _ _ (by grind) (by grind) e
  grind

/-- Section 7.1: "heads has `h/(2 - h)`, where the halfer views have `h`." The two differ at every
    coin. And a half at the waking is correct only with a coin at two thirds. -/
theorem halfers_any_bias (h : K) (h0 : 0 < h) (h1 : h < 1) :
    h / (2-h) ≠ h ∧ (2 * (1/2 : K)) / (1 + 1/2) = 2/3 := by
  have l := arithSmaller h h0 h1
  exact ⟨by grind, by grind⟩

/-! ## Section 4: the fair price and EDT's price at any value of heads -/

/-- Section 4: "to the buyer the ticket is worth `π(H) · (1 - x) - (1 - π(H)) · x = π(H) - x`, and
    to the seller it is worth `x - π(H)`. The price that favors neither side is `π(H)`", with any
    value `g` for heads. -/
theorem fair_price (g x : K) :
    g*(1-x) - (1-g)*x = g - x ∧ (g*(1-x) - (1-g)*x = 0 ↔ x = g) := by
  exact ⟨by grind, by grind⟩

/-- Section 4: "Whatever value it has between 0 and 1, the fair price is that value, and EDT's
    price is less, since `2 - π(H) > 1`. So EDT needs two values for heads." EDT's price is
    `g/(2 - g)`; it is below `g`; and it is the fair price only for another value of heads. -/
theorem edt_price_any (g : K) (g0 : 0 < g) (g1 : g < 1) :
    (∀ x : K, g*(1-x) - (1-g)*(2*x) = 0 ↔ x = g / (2-g)) ∧ g / (2-g) < g ∧
    (∀ g' : K, (g'*(1 - g/(2-g)) - (1-g')*(g/(2-g)) = 0) → g' ≠ g) := by
  have l := arithSmaller g g0 g1
  refine ⟨fun x => ?_, l, fun g' e => ?_⟩
  · have k := div_mul_self g (2-g) (by grind)
    constructor
    · intro e; apply eq_div _ _ _ (by grind); grind
    · intro e; rw [e]; generalize g / (2-g) = v at *; grind
  · generalize g / (2-g) = v at *; grind

/-- Section 4: "At 1/5, the buyer at every waking gains four fifths on the single heads ticket and
    loses two fifths on the two tails tickets together. By the recording, the coin outcomes are
    equally probable. So the buyer gains 1/5 on average, and the seller loses that amount. At 1/3
    neither side does." And with a coin of any value `h`, the price at which neither side gains
    over the whole experiment is `h/(2 - h)`, the proved value of heads. -/
theorem whole_experiment (h : K) (h0 : 0 < h) (h1 : h < 1) :
    (1 - (1/5 : K) = 4/5 ∧ 2 * (1/5 : K) = 2/5 ∧
      (1/2 : K) * (4/5) - (1/2) * (2/5) = 1/5 ∧
      (1/2 : K) * (1 - 1/3) - (1/2) * (2 * (1/3)) = 0) ∧
    (∀ x : K, h*(1-x) - (1-h)*(2*x) = 0 ↔ x = h / (2-h)) :=
  ⟨by grind, (edt_price_any h h0 h1).1⟩

/-! ## Sections 7.3 and 8.1: a rule that divides each outcome among the members of a class -/

/-- Section 7.3: "The construction holds in the rule's own measure iff the class, with your
    wakings counted, has the same number of members in all four outcomes ... The rule divides each
    outcome by the number of its members. So the three outcomes keep the recording's proportions
    iff the numbers are equal." For two outcomes with values `w`, `w'` and `n`, `n'` members: the
    divided values are in the proportion `w` to `w'` iff `n = n'`. -/
theorem proportions_kept_iff (w w' n n' : K) (hw : 0 < w) (hw' : 0 < w') (hn : 0 < n)
    (hn' : 0 < n') : (w / n) * w' = (w' / n') * w ↔ n = n' := by
  have k1 := div_mul_self w n (by grind)
  have k2 := div_mul_self w' n' (by grind)
  constructor
  · intro e
    generalize w / n = u at *
    generalize w' / n' = v at *
    have f : (w * w') * (n' - n) = 0 := by
      have : u * w' * (n * n') = v * w * (n * n') := by rw [e]
      grind
    rcases kmul_eq_zero.mp f with z | z
    · rcases kmul_eq_zero.mp z with z | z <;> grind
    · grind
  · intro e; subst e
    generalize w / n = u at *
    generalize w' / n = v at *
    grind

/-- Section 7.3: with `nH` members on each heads outcome and `nT` on each tails outcome, one
    waking of yours on heads and two on tails, the rule gives heads `h · nT` to `2 · (1 - h) · nH`.
    That is the proved `h` to `2 · (1 - h)` iff `nH = nT` ("There are two in every outcome, and the
    rule gives 1/3"), and it is `h` to `1 - h` with one on heads and two on tails ("Take the other
    participant out, and the rule gives 1/2"). -/
theorem rule_by_members (h nH nT : K) (h0 : 0 < h) (h1 : h < 1) (hH : 0 < nH) (hT : 0 < nT) :
    (h / nH) * (2 * (1-h) * nH) = (2 * ((1-h) / nT)) * (h * nT) ∧
    (h * nT * (2 * (1-h)) = 2 * (1-h) * nH * h ↔ nH = nT) ∧
    (nH = 1 → nT = 2 → h * nT * (1-h) = 2 * (1-h) * nH * h) := by
  have k1 := div_mul_self h nH (by grind)
  have k2 := div_mul_self (1-h) nT (by grind)
  refine ⟨?_, ?_, ?_⟩
  · generalize h / nH = u at *; generalize (1-h) / nT = v at *; grind
  · constructor
    · intro e
      have f : (h * (1-h)) * (nT - nH) = 0 := by grind
      have p : 0 < h * (1-h) := kmul_pos h0 (by grind)
      rcases kmul_eq_zero.mp f with z | z <;> grind
    · intro e; subst e; grind
  · intro e1 e2; subst e1; subst e2; grind

/-- Sections 7.3 and 8.1, with `N` outsiders: "the rule gives each waking on tails
    `(N+1)/(N+2)` of what it gives the waking on heads. Added together, the two on tails are
    `2 · (N+1)/(N+2)` to one on heads: 1 at `N = 0`, 4/3 at `N = 1`, 3/2 at `N = 2`", and "the
    wakings on tails are fewer than two to the one on heads" at every `N`. -/
theorem outsiders_wakings (N : Nat) :
    2 * (((N:K)+1) / ((N:K)+2)) < 2 ∧
    2 * (((0:K)+1) / ((0:K)+2)) = 1 ∧ 2 * (((1:K)+1) / ((1:K)+2)) = 4/3 ∧
    2 * (((2:K)+1) / ((2:K)+2)) = 3/2 := by
  have hn : (0:K) ≤ (N:K) := knatcast_nonneg N
  generalize (N:K) = n at *
  refine ⟨?_, by grind, by grind, by grind⟩
  have k := div_mul_self (n+1) (n+2) (by grind)
  generalize (n+1) / (n+2) = u at *
  rcases Classical.em (u < 1) with z | z
  · grind
  · have : 0 ≤ (u - 1) * (n + 2) := kmul_nonneg (by grind) (by grind)
    grind

/-- Section 7.3: "So the rule's value is correct only for another coin." With one outsider and the
    fair coin the rule gives heads 3/7 at the waking, and by the algebraic converse that answer is
    correct with a coin at 3/5. Also: the average of 3/5 and 1/2 is 11/20 (used in an earlier form
    of section 8.1). -/
theorem outsiders_other_coin :
    ((1/2 : K) * (1+2)) / ((1/2) * (1+2) + 2 * (1 - 1/2) * (1+1)) = 3/7 ∧
    (2 * (3/7 : K)) / (1 + 3/7) = 3/5 ∧ ((3/5 : K) + 1/2) / 2 = 11/20 := by
  exact ⟨by grind, by grind, by grind⟩

/-- Section 8.1, the pairs: "It has `b · (1 - b)`, and the second order has `(1 - b) · b`, the
    same product. So given that the trials of a pair differ, each order has 1/2, whatever `b`
    is." -/
theorem step1_pairs (b : K) (b0 : 0 < b) (b1 : b < 1) :
    b * (1-b) = (1-b) * b ∧ b * (1-b) / (b * (1-b) + (1-b) * b) = 1/2 := by
  have p : 0 < b * (1-b) := kmul_pos b0 (by grind)
  refine ⟨by grind, ?_⟩
  have e : b * (1-b) + (1-b) * b = 2 * (b * (1-b)) := by grind
  have k := cancel 1 2 (b * (1-b)) (by grind) (by grind)
  have e1 : (1:K) * (b * (1-b)) = b * (1-b) := by grind
  rw [e1] at k
  rw [e]; exact k

/-! ## Section 6, the paragraph after (12'): the swap equation at any coin, by a second partition -/

theorem arithBallDay (pC c : K) (ball : pC = c) : pC / 1 = c := by grind

theorem arithOtherDay (h c : K) (h1 : h < 1) : (1-h)*c / (1-h) = c := by
  have k := cancel c 1 (1-h) (by grind) (by grind)
  have e1 : (1-h)*c = c*(1-h) := by grind
  have e2 : (1:K)*(1-h) = 1-h := by grind
  rw [e1]; rw [e2] at k; rw [k]; grind

/-- From `π(C) = c` and the lines: `A' = B'`. -/
theorem arithSwapAny (pC x1 x3 x5 x7 h c A B : K)
    (sC : pC = x1 + 0 + x3 + 0 + x5 + 0 + x7 + 0)
    (l1 : x1 = h*c*A) (l3 : x3 = (1-h)*c*A) (l5 : x5 = 0) (l7 : x7 = (1-h)*c*B) (pc : pC = c)
    (s : (h*c + (1-h)) * A + (h*(1-c) + (1-h)) * B = 1)
    (h0 : 0 < h) (c0 : 0 < c) (c1 : c < 1) : A = B := by
  have e : c * (h*A + (1-h)*(A+B) - 1) = 0 := by grind
  have f : h*A + (1-h)*(A+B) = 1 := by
    rcases kmul_eq_zero.mp e with z | z <;> grind
  have g : h * ((1-c) * (B - A)) = 0 := by grind
  rcases kmul_eq_zero.mp g with z | z
  · grind
  rcases kmul_eq_zero.mp z with z | z <;> grind

section SecondPartition

variable {Ω Ω' : Type} (Pr : Measure K Ω) (H C : Ω → Prop) (hH : Pr.ev H) (hC : Pr.ev C)
  (h c : K) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 ≤ c) (c1 : c ≤ 1)
  (coin : Pr.P H = h) (ball : Pr.P C = c)
  (indep : Pr.P (fun ω => H ω ∧ C ω) = Pr.P H * Pr.P C)
  (π : Measure K Ω') (H' C' a b : Ω' → Prop)
  (hH' : π.ev H') (hC' : π.ev C') (ha : π.ev a) (hb : π.ev b)
  (excl : ∀ ω, ¬ (a ω ∧ b ω)) (exh : ∀ ω, a ω ∨ b ω)
  (q : K) (hq0 : 0 < q) (hq1 : q < 1) (qa : π.P a = q)
  (con1 : π.cond (fun ω => H' ω ∧ C' ω) a = Pr.cond (fun ω => H ω ∧ C ω) (M H C))
  (con2 : π.cond (fun ω => H' ω ∧ ¬ C' ω) a = Pr.cond (fun ω => H ω ∧ ¬ C ω) (M H C))
  (con3 : π.cond (fun ω => ¬ H' ω ∧ C' ω) a = Pr.cond (fun ω => ¬ H ω ∧ C ω) (M H C))
  (con4 : π.cond (fun ω => ¬ H' ω ∧ ¬ C' ω) a = Pr.cond (fun ω => ¬ H ω ∧ ¬ C ω) (M H C))
  (con5 : π.cond (fun ω => H' ω ∧ C' ω) b = Pr.cond (fun ω => H ω ∧ C ω) (T H C))
  (con6 : π.cond (fun ω => H' ω ∧ ¬ C' ω) b = Pr.cond (fun ω => H ω ∧ ¬ C ω) (T H C))
  (con7 : π.cond (fun ω => ¬ H' ω ∧ C' ω) b = Pr.cond (fun ω => ¬ H ω ∧ C ω) (T H C))
  (con8 : π.cond (fun ω => ¬ H' ω ∧ ¬ C' ω) b = Pr.cond (fun ω => ¬ H ω ∧ ¬ C ω) (T H C))
include hH hC h0 h1 c0 c1 coin ball indep hH' hC' ha hb excl exh hq0 hq1 qa con1 con2 con3 con4
  con5 con6 con7 con8

omit h0 c0 c1 hH' hC' ha hb excl exh hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 in
/-- The recording's value of a Monday ball given each event of the second partition, at any coin:
    `Pr(C | you are awakened on the day the ball marks) = c` (that event takes place on every
    outcome) and `Pr(C | you are awakened on the other day) = c` (that event is tails, and the
    ball is independent of the coin). -/
theorem rec_second :
    Pr.cond C (ballDay H C) = c ∧ Pr.cond C (otherDay H C) = c := by
  obtain ⟨o1, o2, o3, o4, dM, dT⟩ := rec_values Pr H C hH hC h c coin ball indep
  have cc := Pr.compl hH
  have n : Pr.P (fun ω => ¬ H ω) = 1 - h := by rw [coin] at cc; grind
  constructor
  · rw [cond_eq Pr (L := C) (fun ω => by simp only [ballDay, M, T]; grind)]
    have e : Pr.P (ballDay H C) = Pr.P (fun _ => True) :=
      Pr.Pcongr (fun ω => by simp only [ballDay, M, T]; grind)
    rw [e, Pr.total]; exact arithBallDay _ c ball
  · rw [cond_eq Pr (L := fun ω => ¬ H ω ∧ C ω)
      (fun ω => by simp only [otherDay, M, T]; grind)]
    have e : Pr.P (otherDay H C) = Pr.P (fun ω => ¬ H ω) :=
      Pr.Pcongr (fun ω => by simp only [otherDay, M, T]; grind)
    rw [e, o3, n]; exact arithOtherDay h c h1

/-- **The swap equation by a second partition, at any coin and any urn with balls of both kinds.**
    Besides the cells `a` and `b`, take two more cells of your measure: `d`, being certain that
    today is the day the ball marks, and `e`, being certain that it is the other day. With the
    construction applied to them at the event `C`, the ball has the urn's proportion `c` in each
    cell. The two cells partition your measure, so by Sure Thing `π(C) = c`. With the lines of
    (11') that is `A' = B'`, and so `π(H | C) = π(H | ¬C)`. Then (12') follows with no further
    hypothesis: `π(H | C) = π(H | ¬C) = π(H) = h/(2 - h)`, less than `Pr(H)`, and the coin is
    `2 · π(H)/(1 + π(H))`. -/
theorem algebraic_proof_by_second_partition (hc0 : 0 < c) (hc1 : c < 1) (d e : Ω' → Prop)
    (hd : π.ev d) (he : π.ev e) (dpos : π.P d ≠ 0) (epos : π.P e ≠ 0)
    (de_and : π.P (fun ω => d ω ∧ e ω) = 0) (de_or : π.P (fun ω => d ω ∨ e ω) = 1)
    (cond_d : π.cond C' d = Pr.cond C (ballDay H C))
    (cond_e : π.cond C' e = Pr.cond C (otherDay H C)) :
    π.P C' = c ∧ Ap q h c = Bp q h c ∧
    π.cond H' C' = π.cond H' (fun ω => ¬ C' ω) ∧
    π.cond H' C' = h / (2-h) ∧ π.P H' = h / (2-h) ∧ π.P H' < Pr.P H ∧
    Pr.P H = 2 * π.P H' / (1 + π.P H') := by
  obtain ⟨r1, r2⟩ := rec_second Pr H C hH hC h c h1 coin ball indep
  have pc : π.P C' = c :=
    π.sure_thing_cells hC' hd he dpos epos (cond_d.trans r1) (cond_e.trans r2) de_and de_or
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lines_h Pr H C hH hC h c h1 coin ball indep π
    H' C' a b ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8
  have hAB := arithSwapAny _ _ _ _ _ h c _ _ (P_C π ha hb hH' hC' excl exh) l1 l3 l5 l7 pc
    (AB_sum q h c h0 h1 c0 c1) h0 hc0 hc1
  have swap := (display12p_iff Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b hH' hC'
    ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hc0 hc1).mpr hAB
  obtain ⟨vC, _, pH, lt⟩ := display12p Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b
    hH' hC' ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hc0 hc1 swap
  obtain ⟨cv, _, _⟩ := algebraic_converse Pr H C hH hC h c h0 h1 c0 c1 coin ball indep π H' C' a b
    hH' hC' ha hb excl exh q hq0 hq1 qa con1 con2 con3 con4 con5 con6 con7 con8 hc0 hc1 swap
    (π.P H') rfl
  exact ⟨pc, hAB, swap, vC, pH, lt, cv⟩

end SecondPartition

/-! ## Section 4: the whole experiment with a coin of any value -/

/-- Section 4: "EDT's price with that value is `h/(4 - 3 · h)`, where the buyer gains
    `2 · h · (1 - h)/(4 - 3 · h)` on average. So the seller loses with any coin." The value is the
    proved `h/(2 - h)`; EDT's price with it is `(h/(2 - h))/(2 - h/(2 - h))`. -/
theorem edt_any_coin (h : K) (h0 : 0 < h) (h1 : h < 1) :
    (h / (2-h)) / (2 - h / (2-h)) = h / (4 - 3*h) ∧
    h * (1 - h / (4 - 3*h)) - (1-h) * (2 * (h / (4 - 3*h))) = 2*h*(1-h) / (4 - 3*h) ∧
    0 < 2*h*(1-h) / (4 - 3*h) := by
  have l := arithSmaller h h0 h1
  have k := div_mul_self h (2-h) (by grind)
  have kx := div_mul_self h (4 - 3*h) (by grind)
  have p : 0 < 2*h*(1-h) := kmul_pos (kmul_pos (by grind) h0) (by grind)
  refine ⟨?_, ?_, pos_div _ _ p (by grind)⟩
  · generalize h / (2-h) = g at *
    generalize h / (4 - 3*h) = x at *
    symm; apply eq_div _ _ _ (by grind)
    have f : (x * (2-g) - g) * (2-h) = 0 := by grind
    rcases kmul_eq_zero.mp f with z | z <;> grind
  · generalize h / (4 - 3*h) = x at *
    apply eq_div _ _ _ (by grind)
    grind

end AlgebraicProof

#print axioms AlgebraicProof.display11p_C
#print axioms AlgebraicProof.display11p_nC
#print axioms AlgebraicProof.display12p_iff
#print axioms AlgebraicProof.display12p
#print axioms AlgebraicProof.from_AB
#print axioms AlgebraicProof.algebraic_converse
#print axioms AlgebraicProof.converse_back
#print axioms AlgebraicProof.two_answers_two_coins
#print axioms AlgebraicProof.end_monday_only
#print axioms AlgebraicProof.end_tuesday_only
#print axioms AlgebraicProof.part1_is_a_case
#print axioms AlgebraicProof.display_after_13
#print axioms AlgebraicProof.footnote6
#print axioms AlgebraicProof.footnote6_fair
#print axioms AlgebraicProof.footnote6_tails
#print axioms AlgebraicProof.halfers_any_bias
#print axioms AlgebraicProof.fair_price
#print axioms AlgebraicProof.edt_price_any
#print axioms AlgebraicProof.whole_experiment
#print axioms AlgebraicProof.proportions_kept_iff
#print axioms AlgebraicProof.rule_by_members
#print axioms AlgebraicProof.outsiders_wakings
#print axioms AlgebraicProof.outsiders_other_coin
#print axioms AlgebraicProof.step1_pairs
#print axioms AlgebraicProof.algebraic_proof_by_second_partition
#print axioms AlgebraicProof.edt_any_coin
