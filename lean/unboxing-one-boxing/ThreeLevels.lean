/- The three levels of section 7.2, and the planning level. Lean 4.36.0, core only. -/
namespace Levels
theorem between (d w : Rat) (d0 : 0 < d) (d1 : d < 1) (e : w * (1 + d) = 2) : 1 < w ∧ w < 2 := by
  constructor
  · refine Rat.not_le.mp (fun h => ?_)
    have := Rat.mul_le_mul_of_nonneg_right h (show (0:Rat) ≤ 1 + d by grind)
    grind
  · refine Rat.not_le.mp (fun h => ?_)
    have := Rat.mul_le_mul_of_nonneg_right h (show (0:Rat) ≤ 1 + d by grind)
    grind
/-- No whole number of wakings. -/
theorem no_whole_number (d : Rat) (n : Int) (d0 : 0 < d) (d1 : d < 1) : (n : Rat) * (1 + d) ≠ 2 := by
  intro e
  have ⟨a, b⟩ := between d n d0 d1 e
  have a' : (1:Int) < n := by exact_mod_cast a
  have b' : n < (2:Int) := by exact_mod_cast b
  omega
/-- The value needed at p is above p: so each needed value calls for another. -/
theorem needs_more (p g d : Rat) (p0 : 0 < p) (p1 : p < 1) (d0 : 0 < d) (e : g * (1 + d * p) = p * (1 + d)) : p < g := by
  refine Rat.not_le.mp (fun h => ?_)
  have a : 0 < d * p := Rat.mul_pos d0 p0
  have b : 0 < d * p * (1 - p) := Rat.mul_pos a (by grind)
  have c := Rat.mul_le_mul_of_nonneg_right h (show (0:Rat) ≤ 1 + d * p by grind)
  grind
theorem below_one (p g d : Rat) (p0 : 0 < p) (p1 : p < 1) (d0 : 0 < d) (e : g * (1 + d * p) = p * (1 + d)) : g < 1 := by
  refine Rat.not_le.mp (fun h => ?_)
  have a : 0 < d * p := Rat.mul_pos d0 p0
  have c := Rat.mul_le_mul_of_nonneg_right h (show (0:Rat) ≤ 1 + d * p by grind)
  grind
/-- It never settles: along any run of needed values each is above the one before. -/
theorem never_settles (d : Rat) (d0 : 0 < d) (q : Nat → Rat) (h0 : 0 < q 0) (h1 : q 0 < 1)
    (s : ∀ n, q (n+1) * (1 + d * q n) = q n * (1 + d)) : ∀ n, 0 < q n ∧ q n < 1 ∧ q n < q (n+1) := by
  intro n
  induction n with
  | zero => exact ⟨h0, h1, needs_more _ _ d h0 h1 d0 (s 0)⟩
  | succ n ih =>
    have a : 0 < q (n+1) := by have := ih.1; have := ih.2.2; grind
    have b := below_one _ _ d ih.1 ih.2.1 d0 (s n)
    exact ⟨a, b, needs_more _ _ d a b d0 (s (n+1))⟩
/-- The planning level with both tails tickets counted names a third, and as a proportion of the wakings is the proved third. -/
theorem planning_level (x : Rat) : ((1/2) * (1 - x) - (1/2) * (2 * x) = 0 ↔ x = 1/3) ∧ (1/2 : Rat) / (1/2 + (1/2) * 2) = 1/3 := by
  constructor
  · constructor <;> intro h <;> grind
  · grind
end Levels

#print axioms Levels.no_whole_number
#print axioms Levels.never_settles
#print axioms Levels.planning_level
