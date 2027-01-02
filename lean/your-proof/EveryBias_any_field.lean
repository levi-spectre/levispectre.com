/- EveryBias.lean with values in any ordered field `K`, the real numbers included. The statements
   are those of EveryBias.lean with `K` for `Rat`. Run:  lean EveryBias_any_field.lean -/

namespace YourProof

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
theorem knatcast_nonneg (N : Nat) : (0:K) ≤ (N : K) := Lean.Grind.OrderedRing.natCast_nonneg

/-! ## The arithmetic of the steps, as statements about rational numbers alone -/

theorem arith1 (h c hc hnc nhc nhnc nh : K) (coin : h = 1/2) (ball : c = 1/2)
    (indep : hc / c = h) (s1 : h = hc + hnc) (s2 : c = hc + nhc) (s3 : nh = nhc + nhnc)
    (cc : h + nh = 1) : hc = 1/4 ∧ hnc = 1/4 ∧ nhc = 1/4 ∧ nhnc = 1/4 := by grind

theorem arith2 (h nh hc hnc pM pT : K) (coin : h = 1/2) (cc : h + nh = 1)
    (o1 : hc = 1/4) (o2 : hnc = 1/4) (dM : pM = hc + nh) (dT : pT = hnc + nh) :
    hc / pM = 1/3 ∧ hnc / pT = 1/3 := by grind

theorem arithCells (PX xa xna y z xb w pa pb pab pbna por pnor r : K)
    (s1 : PX = xa + xna) (s2 : xna = y + z) (s3 : xb = w + y) (s4 : por = pa + pbna)
    (s5 : pb = pab + pbna) (n1 : w ≤ pab) (p1 : 0 ≤ w) (s6 : por + pnor = 1)
    (n2 : z ≤ pnor) (p2 : 0 ≤ z) (a_pos : pa ≠ 0) (b_pos : pb ≠ 0)
    (ra : xa / pa = r) (rb : xb / pb = r)
    (h_and : pab = 0) (h_or : por = 1) : PX = r := by grind

theorem arithTP (PX x1 x2 e e' : K) (s : PX = x1 + x2) (he : e ≠ 0) (he' : e' ≠ 0) :
    PX = e * (x1 / e) + e' * (x2 / e') := by grind

theorem arithWithin (x1 x2 p1 p2 c : K) (h1 : x1 / p1 = c) (h2 : x2 / p2 = c)
    (a : 0 < p1) (b : 0 < p2) : (x1 + x2) / (p1 + p2) = c := by grind

theorem arithScale (t x e : K) (ht : t ≠ 0) (he : e ≠ 0) : (t * x) / (t * e) = x / e := by
  grind

theorem arithEdge (PX x1 x2 e ne c : K) (s : PX = x1 + x2) (cc : e + ne = 1) (he : e = 1)
    (n : x2 ≤ ne) (p : 0 ≤ x2) (h : x1 / e = c) : PX = c := by grind

theorem arithST (PX x1 x2 b b' : K) (s : PX = x1 + x2) (c : b + b' = 1)
    (hb : b ≠ 0) (hb' : b' ≠ 0) (h : x1 / b = x2 / b') : PX = x1 / b := by grind

/-- A standard (finitely additive) probability measure on an algebra of events.
    Events are sets of points of `Ω`, written as predicates. Only three things are asked:
    values are not negative, the whole has 1, and values add over exclusive events. -/
structure Measure (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] (Ω : Type) where
  /-- which sets of points are events (the algebra) -/
  ev : (Ω → Prop) → Prop
  ev_true : ev (fun _ => True)
  ev_not : ∀ {A : Ω → Prop}, ev A → ev (fun ω => ¬ A ω)
  ev_and : ∀ {A B : Ω → Prop}, ev A → ev B → ev (fun ω => A ω ∧ B ω)
  /-- the measure -/
  P : (Ω → Prop) → K
  nonneg : ∀ {A : Ω → Prop}, ev A → 0 ≤ P A
  total : P (fun _ => True) = 1
  add : ∀ {A B : Ω → Prop}, ev A → ev B → (∀ ω, ¬ (A ω ∧ B ω)) →
    P (fun ω => A ω ∨ B ω) = P A + P B

variable {Ω : Type} (m : Measure K Ω)

namespace Measure

/-- The conditional probability of `X` given `B`: the ratio of two values of the measure. -/
def cond (X B : Ω → Prop) : K := m.P (fun ω => X ω ∧ B ω) / m.P B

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

/-- An event splits over another event and its negation. -/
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

/-- An event and its negation have 1 together. -/
theorem compl {B : Ω → Prop} (hB : m.ev B) : m.P B + m.P (fun ω => ¬ B ω) = 1 := by
  have h := m.split m.ev_true hB
  have e1 : (fun ω => True ∧ B ω) = B := by funext ω; simp
  have e2 : (fun ω => True ∧ ¬ B ω) = (fun ω => ¬ B ω) := by funext ω; simp
  rw [e1, e2, m.total] at h; exact h.symm

/-- A part has no more than the whole. -/
theorem mono {A B : Ω → Prop} (hA : m.ev A) (hB : m.ev B) (h : ∀ ω, A ω → B ω) :
    m.P A ≤ m.P B := by
  have s := m.split hB hA
  have e : (fun ω => B ω ∧ A ω) = A := by
    funext ω; apply propext; exact ⟨fun h => h.2, fun a => ⟨h ω a, a⟩⟩
  rw [e] at s
  have n := m.nonneg (m.ev_and hB (m.ev_not hA))
  grind

/-- **Sure Thing** (the paper, end of section 1.3):
    `π(X | B) = π(X | ¬B)  ⊨  π(X) = π(X | B)`.
    Both conditional probabilities are defined, that is, `B` and `¬B` have positive value. -/
theorem sure_thing {X B : Ω → Prop} (hX : m.ev X) (hB : m.ev B)
    (hB0 : m.P B ≠ 0) (hB1 : m.P (fun ω => ¬ B ω) ≠ 0)
    (h : m.cond X B = m.cond X (fun ω => ¬ B ω)) :
    m.P X = m.cond X B := by
  have s := m.split hX hB
  have c := m.compl hB
  unfold cond at *
  exact arithST _ _ _ _ _ s c hB0 hB1 h

/-- The impossible event has 0. -/
theorem P_false : m.P (fun _ => False) = 0 := by
  have c := m.compl m.ev_true
  have e : (fun (_ : Ω) => ¬ True) = (fun _ => False) := by funext ω; simp
  rw [e, m.total] at c
  grind

/-- **Sure Thing over two cells that partition the measure**, at any ratio `r`:
    if `π(X | a) = π(X | b) = r`, `π(a ∧ b) = 0` and `π(a ∨ b) = 1`, then `π(X) = r`.
    Step (5) of the main proof is this at `r = 1/3`. Step (S2) of section 5.1 is this in the
    later measure. -/
theorem sure_thing_cells {X a b : Ω → Prop} {r : K} (hX : m.ev X) (ha : m.ev a) (hb : m.ev b)
    (a_pos : m.P a ≠ 0) (b_pos : m.P b ≠ 0)
    (ra : m.cond X a = r) (rb : m.cond X b = r)
    (h_and : m.P (fun ω => a ω ∧ b ω) = 0) (h_or : m.P (fun ω => a ω ∨ b ω) = 1) :
    m.P X = r := by
  -- X splits over a; the part outside a splits over b
  have s1 := m.split hX ha
  have s2 := m.split (m.ev_and hX (m.ev_not ha)) hb
  -- X and b splits over a
  have s3 := m.split (m.ev_and hX hb) ha
  -- a or b splits over a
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
  -- b splits over a
  have s5 := m.split hb ha
  have e5 : (fun ω => b ω ∧ a ω) = (fun ω => a ω ∧ b ω) := by
    funext ω; apply propext; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [e5] at s5
  -- what lies in X, a and b together has no more than a and b together: nothing
  have n1 : m.P (fun ω => (X ω ∧ b ω) ∧ a ω) ≤ m.P (fun ω => a ω ∧ b ω) :=
    m.mono (m.ev_and (m.ev_and hX hb) ha) (m.ev_and ha hb) (fun ω h => ⟨h.2, h.1.2⟩)
  have p1 := m.nonneg (m.ev_and (m.ev_and hX hb) ha)
  -- what lies in X outside both a and b has no more than what lies outside both: nothing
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

/-- **Total probability** (not a step in the paper). `π(X) = π(E) π(X | E) + π(¬E) π(X | ¬E)`. -/
theorem total_probability {X E : Ω → Prop} (hX : m.ev X) (hE : m.ev E)
    (hE0 : m.P E ≠ 0) (hE1 : m.P (fun ω => ¬ E ω) ≠ 0) :
    m.P X = m.P E * m.cond X E + m.P (fun ω => ¬ E ω) * m.cond X (fun ω => ¬ E ω) := by
  have s := m.split hX hE
  unfold cond
  exact arithTP _ _ _ _ _ s hE0 hE1

/-- **(S1): Sure Thing inside `E`.** If two exclusive cells make up `E` and `X` has the ratio `c`
    in each of them, then `π(X | E) = c`. -/
theorem sure_thing_within {X E a1 a2 : Ω → Prop} {c : K} (hX : m.ev X)
    (ha1 : m.ev a1) (ha2 : m.ev a2)
    (cells : ∀ ω, E ω ↔ (a1 ω ∨ a2 ω)) (excl : ∀ ω, ¬ (a1 ω ∧ a2 ω))
    (pos1 : m.P a1 ≠ 0) (pos2 : m.P a2 ≠ 0)
    (r1 : m.cond X a1 = c) (r2 : m.cond X a2 = c) : m.cond X E = c := by
  have eE : E = (fun ω => a1 ω ∨ a2 ω) := by funext ω; exact propext (cells ω)
  subst eE
  have pE : m.P (fun ω => a1 ω ∨ a2 ω) = m.P a1 + m.P a2 := m.add ha1 ha2 excl
  have pXE : m.P (fun ω => (X ω ∧ a1 ω) ∨ (X ω ∧ a2 ω))
      = m.P (fun ω => X ω ∧ a1 ω) + m.P (fun ω => X ω ∧ a2 ω) :=
    m.add (m.ev_and hX ha1) (m.ev_and hX ha2) (fun ω h => excl ω ⟨h.1.2, h.2.2⟩)
  have e : (fun ω => X ω ∧ (a1 ω ∨ a2 ω)) = (fun ω => (X ω ∧ a1 ω) ∨ (X ω ∧ a2 ω)) := by
    funext ω; apply propext; constructor
    · intro h; cases h.2 with
      | inl x => exact Or.inl ⟨h.1, x⟩
      | inr x => exact Or.inr ⟨h.1, x⟩
    · intro h; cases h with
      | inl x => exact ⟨x.1, Or.inl x.2⟩
      | inr x => exact ⟨x.1, Or.inr x.2⟩
  have n1 := m.nonneg ha1
  have n2 := m.nonneg ha2
  have q1 : 0 < m.P a1 := by grind
  have q2 : 0 < m.P a2 := by grind
  unfold cond at *
  rw [e, pXE, pE]
  exact arithWithin _ _ _ _ _ r1 r2 q1 q2

/-- **(S2) at the edge, where the one cell is all of `E`.** In any measure in which `E` is
    certain and `X` has the ratio `c` given `E`, the unconditional probability of `X` is `c`. -/
theorem certain_gives_ratio {X E : Ω → Prop} {c : K} (hX : m.ev X) (hE : m.ev E)
    (E_certain : m.P E = 1) (ratio : m.cond X E = c) : m.P X = c := by
  have s := m.split hX hE
  have cc := m.compl hE
  have n : m.P (fun ω => X ω ∧ ¬ E ω) ≤ m.P (fun ω => ¬ E ω) :=
    m.mono (m.ev_and hX (m.ev_not hE)) (m.ev_not hE) (fun ω h => h.2)
  have p := m.nonneg (m.ev_and hX (m.ev_not hE))
  unfold cond at ratio
  exact arithEdge _ _ _ _ _ _ s cc E_certain n p ratio

end Measure

/-! ## Steps (1) and (2): the recording's measure, written `Pr` here -/

section Recording

variable (Pr : Measure K Ω) (H C : Ω → Prop)

/-- You are awakened on Monday: heads with a Monday ball, or tails. -/
def M : Ω → Prop := fun ω => (H ω ∧ C ω) ∨ ¬ H ω
/-- You are awakened on Tuesday: heads with a Tuesday ball, or tails. -/
def T : Ω → Prop := fun ω => (H ω ∧ ¬ C ω) ∨ ¬ H ω

/-! ## The wrong value at any bias (section 2.1 of the paper) -/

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

theorem arithBias1 (h c hc hnc nhc nhnc nh b : K) (coin : h = b) (ball : c = 1/2)
    (indep : hc / c = h) (s1 : h = hc + hnc) (s2 : c = hc + nhc) (s3 : nh = nhc + nhnc)
    (cc : h + nh = 1) :
    hc = b/2 ∧ hnc = b/2 ∧ nhc = (1-b)/2 ∧ nhnc = (1-b)/2 := by grind

theorem arithBias2 (nh hc hnc pM pT b : K) (_h0 : 0 < b) (h1 : b < 1) (cc : b + nh = 1)
    (o1 : hc = b/2) (o2 : hnc = b/2) (dM : pM = hc + nh) (dT : pT = hnc + nh) :
    hc / pM = b/(2-b) ∧ hnc / pT = b/(2-b) := by
  have p : (2 - b) ≠ 0 := by grind
  have q : pM = (2-b)/2 := by grind
  have r : pT = (2-b)/2 := by grind
  subst o1; subst o2; rw [q, r]
  constructor <;> grind

theorem arithSmaller (b : K) (h0 : 0 < b) (h1 : b < 1) : b/(2-b) < b := by
  have p : (0:K) < 2 - b := by grind
  rw [kdiv_lt_iff p]
  have : 0 < b * (1 - b) := kmul_pos h0 (by grind)
  grind

/-- **(1')** The coin has any value `b`, a Monday ball has 1/2, and the two are independent. -/
theorem step1_any (b : K) (hH : Pr.ev H) (hC : Pr.ev C)
    (coin : Pr.P H = b) (ball : Pr.P C = 1/2) (indep : Pr.cond H C = Pr.P H) :
    Pr.P (fun ω => H ω ∧ C ω) = b/2 ∧ Pr.P (fun ω => H ω ∧ ¬ C ω) = b/2 ∧
    Pr.P (fun ω => ¬ H ω ∧ C ω) = (1-b)/2 ∧ Pr.P (fun ω => ¬ H ω ∧ ¬ C ω) = (1-b)/2 := by
  have s1 := Pr.split hH hC
  have s2 := Pr.split hC hH
  have s3 := Pr.split (Pr.ev_not hH) hC
  have c := Pr.compl hH
  have e : (fun ω => C ω ∧ H ω) = (fun ω => H ω ∧ C ω) := by
    funext ω; apply propext; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have e' : (fun ω => C ω ∧ ¬ H ω) = (fun ω => ¬ H ω ∧ C ω) := by
    funext ω; apply propext; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [e, e'] at s2
  unfold Measure.cond at indep
  exact arithBias1 _ _ _ _ _ _ _ b coin ball indep s1 s2 s3 c

/-- **(2')** `Pr(H | [M]) = Pr(H | [T]) = b/(2-b)`. -/
theorem step2_any (b : K) (h0 : 0 < b) (h1 : b < 1) (hH : Pr.ev H) (hC : Pr.ev C)
    (coin : Pr.P H = b) (ball : Pr.P C = 1/2) (indep : Pr.cond H C = Pr.P H) :
    Pr.cond H (M H C) = b/(2-b) ∧ Pr.cond H (T H C) = b/(2-b) := by
  obtain ⟨o1, o2, o3, o4⟩ := step1_any Pr H C b hH hC coin ball indep
  have c := Pr.compl hH
  rw [coin] at c
  -- heads together with a Monday waking is heads with a Monday ball; likewise for Tuesday
  have eM : (fun ω => H ω ∧ M H C ω) = (fun ω => H ω ∧ C ω) := by
    funext ω; apply propext; unfold M; constructor
    · intro h; cases h.2 with
      | inl hc => exact hc
      | inr nh => exact absurd h.1 nh
    · intro h; exact ⟨h.1, Or.inl h⟩
  have eT : (fun ω => H ω ∧ T H C ω) = (fun ω => H ω ∧ ¬ C ω) := by
    funext ω; apply propext; unfold T; constructor
    · intro h; cases h.2 with
      | inl hc => exact hc
      | inr nh => exact absurd h.1 nh
    · intro h; exact ⟨h.1, Or.inl h⟩
  -- a Monday waking is: heads with a Monday ball, or tails (two exclusive events)
  have aM := Pr.add (Pr.ev_and hH hC) (Pr.ev_not hH) (by intro ω h; exact h.2 h.1.1)
  have aT := Pr.add (Pr.ev_and hH (Pr.ev_not hC)) (Pr.ev_not hH) (by intro ω h; exact h.2 h.1.1)
  have dM : Pr.P (M H C) = Pr.P (fun ω => H ω ∧ C ω) + Pr.P (fun ω => ¬ H ω) := aM
  have dT : Pr.P (T H C) = Pr.P (fun ω => H ω ∧ ¬ C ω) + Pr.P (fun ω => ¬ H ω) := aT
  unfold Measure.cond
  rw [eM, eT]
  exact arithBias2 _ _ _ _ _ b h0 h1 c o1 o2 dM dT

end Recording

/-- **Every bias (5').** Your proof with a coin of any value `b`, `0 < b < 1`: heads has
    `b/(2-b)`, which is less than `b`. -/
theorem every_bias {Ω Ω' : Type} (b : K) (h0 : 0 < b) (h1 : b < 1)
    (Pr : Measure K Ω) (H C : Ω → Prop) (hH : Pr.ev H) (hC : Pr.ev C)
    (coin : Pr.P H = b) (ball : Pr.P C = 1/2) (indep : Pr.cond H C = Pr.P H)
    (π : Measure K Ω') (H' a a' : Ω' → Prop) (hH' : π.ev H') (ha : π.ev a) (hb : π.ev a')
    (a_pos : π.P a ≠ 0) (b_pos : π.P a' ≠ 0)
    (construction_a : π.cond H' a = Pr.cond H (M H C))
    (construction_b : π.cond H' a' = Pr.cond H (T H C))
    (four_and : π.P (fun ω => a ω ∧ a' ω) = 0) (four_or : π.P (fun ω => a ω ∨ a' ω) = 1) :
    π.P H' = b/(2-b) ∧ π.P H' < b := by
  obtain ⟨m2, t2⟩ := step2_any Pr H C b h0 h1 hH hC coin ball indep
  have v := π.sure_thing_cells hH' ha hb a_pos b_pos (construction_a.trans m2)
    (construction_b.trans t2) four_and four_or
  exact ⟨v, by rw [v]; exact arithSmaller b h0 h1⟩

/-- One third for heads is the case `b = 1/2`. -/
theorem third_is_a_case : (1/2 : K)/(2 - 1/2) = 1/3 := by grind

/-- Heads' two wakings, one with each kind of ball, are exclusive and together heads. Whatever
    shares `s` and `1 - s` of the toss's value `b` they have, heads has `b`. -/
theorem any_division {Ω : Type} (m : Measure K Ω) (W1 W2 : Ω → Prop) (h1 : m.ev W1)
    (h2 : m.ev W2) (excl : ∀ ω, ¬ (W1 ω ∧ W2 ω)) (b s : K)
    (v1 : m.P W1 = s * b) (v2 : m.P W2 = (1 - s) * b) :
    m.P (fun ω => W1 ω ∨ W2 ω) = b := by
  rw [m.add h1 h2 excl, v1, v2]; grind

/-! ## Any coin and any urn, without the swap -/

theorem arithCellBelow (h c : K) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 < c) (c1 : c < 1) :
    h * c / (h * c + (1 - h)) < h := by
  have p : 0 < h * c := kmul_pos h0 c0
  have d : 0 < h * c + (1 - h) := by grind
  rw [kdiv_lt_iff d]
  have k : 0 < h * ((1 - h) * (1 - c)) := kmul_pos h0 (kmul_pos (by grind) (by grind))
  grind

theorem arithMix (PH xa xb pa pb h : K) (s : PH = xa + xb) (t : pa + pb = 1)
    (a0 : 0 < pa) (b0 : 0 < pb) (la : xa / pa < h) (lb : xb / pb < h) : PH < h := by
  rw [kdiv_lt_iff a0] at la; rw [kdiv_lt_iff b0] at lb
  have e : h * pa + h * pb = h := by rw [← Lean.Grind.Semiring.left_distrib, t]; grind
  grind

/-- Given a Monday waking, and given a Tuesday waking, heads is below the coin's own bias `h` in the
    recording's measure, at any coin `h` and any urn `c`. -/
theorem cells_below {Ω : Type} (h c : K) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 < c) (c1 : c < 1)
    (Pr : Measure K Ω) (H C : Ω → Prop) (hH : Pr.ev H) (hC : Pr.ev C)
    (coin : Pr.P H = h) (ball : Pr.P C = c) (indep : Pr.cond H C = Pr.P H) :
    Pr.cond H (M H C) < h ∧ Pr.cond H (T H C) < h := by
  have s1 := Pr.split hH hC
  have k := Pr.compl hH
  have cz : c ≠ 0 := by grind
  have o1 : Pr.P (fun ω => H ω ∧ C ω) = h * c := by
    unfold Measure.cond at indep; rw [ball, coin] at indep; grind
  have o2 : Pr.P (fun ω => H ω ∧ ¬ C ω) = h * (1 - c) := by rw [coin, o1] at s1; grind
  have nh : Pr.P (fun ω => ¬ H ω) = 1 - h := by rw [coin] at k; grind
  have eM : (fun ω => H ω ∧ M H C ω) = (fun ω => H ω ∧ C ω) := by
    funext ω; apply propext; unfold M; constructor
    · intro x; cases x.2 with
      | inl y => exact y
      | inr n => exact absurd x.1 n
    · intro x; exact ⟨x.1, Or.inl x⟩
  have eT : (fun ω => H ω ∧ T H C ω) = (fun ω => H ω ∧ ¬ C ω) := by
    funext ω; apply propext; unfold T; constructor
    · intro x; cases x.2 with
      | inl y => exact y
      | inr n => exact absurd x.1 n
    · intro x; exact ⟨x.1, Or.inl x⟩
  have dM : Pr.P (M H C) = h * c + (1 - h) := by
    have a := Pr.add (Pr.ev_and hH hC) (Pr.ev_not hH) (by intro ω x; exact x.2 x.1.1)
    rw [o1, nh] at a; exact a
  have dT : Pr.P (T H C) = h * (1 - c) + (1 - h) := by
    have a := Pr.add (Pr.ev_and hH (Pr.ev_not hC)) (Pr.ev_not hH) (by intro ω x; exact x.2 x.1.1)
    rw [o2, nh] at a; exact a
  unfold Measure.cond
  rw [eM, eT, o1, o2, dM, dT]
  exact ⟨arithCellBelow h c h0 h1 c0 c1, arithCellBelow h (1 - c) h0 h1 (by grind) (by grind)⟩

/-- **The wrong value at any coin and any urn.** No swap and no value of the two cells is used. Your
    cells, `a` and not-`a`, are both possible and keep the recording's ratios for heads. Then heads
    is below the coin's own bias `h`, at every `h` and every `c` strictly between 0 and 1. -/
theorem below_at_any_bias {Ω Ω' : Type} (h c : K) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 < c)
    (c1 : c < 1) (Pr : Measure K Ω) (H C : Ω → Prop) (hH : Pr.ev H) (hC : Pr.ev C)
    (coin : Pr.P H = h) (ball : Pr.P C = c) (indep : Pr.cond H C = Pr.P H)
    (π : Measure K Ω') (H' a : Ω' → Prop) (hH' : π.ev H') (ha : π.ev a)
    (a_pos : 0 < π.P a) (b_pos : 0 < π.P (fun ω => ¬ a ω))
    (construction_a : π.cond H' a = Pr.cond H (M H C))
    (construction_b : π.cond H' (fun ω => ¬ a ω) = Pr.cond H (T H C)) :
    π.P H' < h := by
  obtain ⟨m, t⟩ := cells_below h c h0 h1 c0 c1 Pr H C hH hC coin ball indep
  rw [← construction_a] at m; rw [← construction_b] at t
  exact arithMix _ _ _ _ _ h (π.split hH' ha) (π.compl ha) a_pos b_pos m t

/-! ## The rule: each outcome's probability divided between its wakings, in any way -/

/-- The six wakings. The two heads outcomes have one waking each; the two tails outcomes have two
    each, with shares `u`, `1 - u` and `v`, `1 - v`, any at all. The total is 1 and heads has `h`,
    which is never the proved `h/(2 - h)`. -/
theorem rule_at_any_shares (h c u v : K) (h0 : 0 < h) (h1 : h < 1) :
    h*c + h*(1-c) + ((1-h)*c*u + (1-h)*c*(1-u)) + ((1-h)*(1-c)*v + (1-h)*(1-c)*(1-v)) = 1 ∧
    h*c + h*(1-c) = h ∧ h ≠ h/(2-h) := by
  refine ⟨by grind, by grind, fun e => ?_⟩
  have l := arithSmaller h h0 h1
  rw [← e] at l; grind

/-! ## Section 7.3: self-sampling with `N` outsiders, at any bias -/

/-- Each heads waking has `1/(N+1)` of its outcome and each tails waking `1/(N+2)` of its outcome;
    there are two tails wakings to an outcome. Heads to tails is as `h(N+2)` to `2(1-h)(N+1)`,
    heads is above the proved `h/(2 - h)`, and so differs from it, at every `N`. -/
theorem outsiders_any_bias (h : K) (N : Nat) (h0 : 0 < h) (h1 : h < 1) :
    (h/((N:K)+1)) * (2*(1-h)*((N:K)+1)) = (2*((1-h)/((N:K)+2))) * (h*((N:K)+2)) ∧
    h/(2-h) < h*((N:K)+2) / (h*((N:K)+2) + 2*(1-h)*((N:K)+1)) := by
  have hn : (0:K) ≤ (N:K) := by grind
  generalize (N:K) = n at *
  have n1 : n + 1 ≠ 0 := by grind
  have n2 : n + 2 ≠ 0 := by grind
  refine ⟨by grind, ?_⟩
  have d1 : 0 < 2 - h := by grind
  have p1 : 0 < h*(n+2) := kmul_pos h0 (by grind)
  have p2 : 0 < (1-h)*(n+1) := kmul_pos (by grind) (by grind)
  have d2 : 0 < h*(n+2) + 2*(1-h)*(n+1) := by grind
  rw [kdiv_lt_iff d1]
  have e : h*(n+2) / (h*(n+2) + 2*(1-h)*(n+1)) * (2-h)
      = (h*(n+2)*(2-h)) / (h*(n+2) + 2*(1-h)*(n+1)) := by grind
  rw [e, klt_div_iff d2]
  have k : 0 < h*(1-h) := kmul_pos h0 (by grind)
  grind

/-! ## The exact value at any coin and any urn: the swap -/

/-- The tag-swapping lemma, at any bias `h` of the coin and any distribution `c` of the urn. `s` and `t` are the common factors of your two cells: by the
    construction each cell keeps the recording's proportions. The swap: the odds of the Monday to
    the Tuesday waking, given tails and a Monday ball, are the odds of the Tuesday to the Monday
    waking, given tails and a Tuesday ball (here as equal products of the four values). Then
    `s = t = 1/(2 - h)`, and heads is `h/(2 - h)`, whatever `c` is. No measure that meets the
    conditions gives heads another value. -/
theorem tag_swapping_lemma (h c s t : K) (h1 : h < 1) (c0 : 0 < c) (c1 : c < 1) (s0 : 0 < s) (t0 : 0 < t)
    (swap : ((1-h)*c*s) * ((1-h)*(1-c)*s) = ((1-h)*c*t) * ((1-h)*(1-c)*t))
    (total : h*c*s + (1-h)*c*s + (1-h)*(1-c)*s + h*(1-c)*t + (1-h)*c*t + (1-h)*(1-c)*t = 1) :
    s = t ∧ s * (2 - h) = 1 ∧ (h*c*s + h*(1-c)*t) * (2 - h) = h := by
  have k1 : (1-h) ≠ 0 := by grind
  have k2 : c ≠ 0 := by grind
  have k3 : (1-c) ≠ 0 := by grind
  have f : (1-h) * ((1-h) * (c * ((1-c) * ((s - t) * (s + t))))) = 0 := by grind
  have st : s = t := by
    rcases kmul_eq_zero.mp f with z | z
    · exact absurd z k1
    rcases kmul_eq_zero.mp z with z | z
    · exact absurd z k1
    rcases kmul_eq_zero.mp z with z | z
    · exact absurd z k2
    rcases kmul_eq_zero.mp z with z | z
    · exact absurd z k3
    rcases kmul_eq_zero.mp z with z | z <;> grind
  subst st
  have u : s * (2 - h) = 1 := by grind
  refine ⟨rfl, u, ?_⟩
  have v : (h*c*s + h*(1-c)*s) * (2 - h) = h * (s * (2 - h)) := by grind
  rw [v, u]; grind

/-- The totals of the two cells are positive. -/
theorem denominators (h c : K) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 < c) (c1 : c < 1) :
    0 < h * c + 1 - h ∧ 0 < h * (1 - c) + 1 - h ∧ 0 < 2 - h := by
  have a : 0 < h * c := kmul_pos h0 c0
  have b : 0 < h * (1 - c) := kmul_pos h0 (by grind)
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem pos_div (x y : K) (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  have h := kmul_pos hx (kinv_pos hy)
  rw [kdiv_def]; exact h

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

/-- The six points of your measure in the uneven urn with a coin of any bias: the cell (`a` or
    `b`) with the outcome. Weights as in section A with `s = t = 1/(2 - h)`:
    `a`: heads-Monday `h c t`, tails-Monday `(1-h) c t`, tails-Tuesday `(1-h)(1-c) t`;
    `b`: heads-Tuesday `h (1-c) t`, tails-Monday `(1-h) c t`, tails-Tuesday `(1-h)(1-c) t`.
    The theorem: the weights are positive and sum to 1; given `a` each outcome has the
    recording's value given a Monday waking, and given `b` given a Tuesday waking (the
    construction); heads given a Monday ball, heads given a Tuesday ball and heads are all
    `h/(2 - h)`; and `pi(C) = c`. So the conditions of section A are met together, at every
    `0 < h < 1` and `0 < c < 1`. -/
theorem model_any_bias (h c t : K) (h0 : 0 < h) (h1 : h < 1) (c0 : 0 < c) (c1 : c < 1)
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
  · exact kmul_pos (kmul_pos h0 c0) tpos
  · exact kmul_pos (kmul_pos q1 c0) tpos
  · exact kmul_pos (kmul_pos q1 q2) tpos
  · exact kmul_pos (kmul_pos h0 q2) tpos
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

end YourProof

#print axioms YourProof.every_bias
#print axioms YourProof.any_division
#print axioms YourProof.cells_below
#print axioms YourProof.below_at_any_bias
#print axioms YourProof.rule_at_any_shares
#print axioms YourProof.outsiders_any_bias
#print axioms YourProof.tag_swapping_lemma
#print axioms YourProof.model_any_bias
