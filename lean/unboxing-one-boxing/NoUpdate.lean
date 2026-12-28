/-
  Lean 4 check for the paper "Unboxing one-boxing: a probabilistic adequacy criterion" (Levi Spectre, December 2026): display (N) of section 5 and the passage around it.

  Stand-alone, Lean 4.36.0, nothing beyond Lean's own library:  lean NoUpdate.lean
  `Measure`, `ind`, the six points and your measure `piModel q` are as in Unboxing.lean,
  without change. `pi` is your measure. `prModel` is the second measure, `Pr`, with the
  recording's values: the four outcomes of (1) at a quarter each. `out` sends a point (an outcome
  together with a day on which it has a waking) to its outcome, so an event `E` of the
  recording's algebra is, at a waking, the event `fun pt => E (out pt)`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace NoUpdate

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

/-- The conditional value: a ratio within one measure (as in YourProof.lean). -/
def Measure.cond {Ω : Type} (m : Measure Ω) (X B : Ω → Prop) : Rat :=
  m.P (fun ω => X ω ∧ B ω) / m.P B

open Classical in
noncomputable def ind (p : Prop) : Rat := if p then 1 else 0

theorem ind_true : ind True = 1 := by simp [ind]
theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_cases (p : Prop) : ind p = 0 ∨ ind p = 1 := by
  unfold ind; split <;> simp
set_option linter.deprecated false in
theorem ind_eq_one {p : Prop} (h : ind p = 1) : p := by
  cases Classical.em p with
  | inl hp => exact hp
  | inr hp => unfold ind at h; rw [if_neg hp] at h; grind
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

theorem wind_nonneg (w : Rat) (hw : 0 ≤ w) (p : Prop) : 0 ≤ w * ind p := by
  rcases ind_cases p with h | h <;> rw [h] <;> grind

/-! ## The second measure: the four outcomes of (1), a quarter each -/

/-- The four outcomes of coin and ball. R1: heads, ball Monday. R2: heads, ball Tuesday.
    R3: tails, ball Monday. R4: tails, ball Tuesday. -/
inductive Outcome | R1 | R2 | R3 | R4
  deriving DecidableEq

def H4 : Outcome → Prop | .R1 => True | .R2 => True | _ => False
/-- `[M]`: you are awakened on Monday. It fails only on heads with the ball marked Tuesday. -/
def M4 : Outcome → Prop | .R2 => False | _ => True
/-- `[T]`: you are awakened on Tuesday. It fails only on heads with the ball marked Monday. -/
def T4 : Outcome → Prop | .R1 => False | _ => True

noncomputable def prModel : Measure Outcome where
  ev := fun _ => True
  ev_true := trivial
  ev_not := fun _ => trivial
  ev_and := fun _ _ => trivial
  P := fun E => 1/4 * ind (E .R1) + 1/4 * ind (E .R2) + 1/4 * ind (E .R3) + 1/4 * ind (E .R4)
  nonneg := by
    intro A _
    have w : (0 : Rat) ≤ 1/4 := by grind
    have h1 := wind_nonneg (1/4) w (A .R1); have h2 := wind_nonneg (1/4) w (A .R2)
    have h3 := wind_nonneg (1/4) w (A .R3); have h4 := wind_nonneg (1/4) w (A .R4)
    grind
  total := by simp only [ind_true]; grind
  add := by
    intro A B _ _ h
    have h1 := ind_or (h .R1); have h2 := ind_or (h .R2)
    have h3 := ind_or (h .R3); have h4 := ind_or (h .R4)
    simp only [h1, h2, h3, h4]; grind

/-! ## Your measure at a waking (copied) -/

inductive Point | R1M | R2T | R3M | R3T | R4M | R4T
  deriving DecidableEq

def Hpt : Point → Prop | .R1M => True | .R2T => True | _ => False
def Mpt : Point → Prop | .R2T => False | _ => True
def Tpt : Point → Prop | .R1M => False | _ => True
def apt : Point → Prop | .R1M => True | .R3M => True | .R4M => True | _ => False
def bpt : Point → Prop | .R2T => True | .R3T => True | .R4T => True | _ => False

/-- The outcome of a point. -/
def out : Point → Outcome
  | .R1M => .R1 | .R2T => .R2 | .R3M => .R3 | .R3T => .R3 | .R4M => .R4 | .R4T => .R4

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

/-- The sets on the six points are the events of the recording, read at a waking. -/
theorem lift_agrees (pt : Point) :
    (Hpt pt ↔ H4 (out pt)) ∧ (Mpt pt ↔ M4 (out pt)) ∧ (Tpt pt ↔ T4 (out pt)) := by
  cases pt <;> simp [Hpt, H4, Mpt, M4, Tpt, T4, out]

/-! ## "Take an earlier time."

"Given the recording, you would have been certain then that you would be awakened at least once,
on Monday or on Tuesday. ... In Pr the event has the value 1, and heads given it is still 1/2:
Pr(H | [M] or [T]) = Pr(H) = 1/2. (By Amin's recording, [M] or [T] takes place on each of the
four outcomes of (1), so Pr([M] or [T]) = 1.)" -/
theorem earlier_time :
    (∀ o, M4 o ∨ T4 o) ∧
    prModel.P (fun o => M4 o ∨ T4 o) = 1 ∧
    prModel.P H4 = 1/2 ∧
    prModel.cond H4 (fun o => M4 o ∨ T4 o) = 1/2 := by
  have hall : ∀ o, M4 o ∨ T4 o := by intro o; cases o <;> simp [M4, T4]
  have hMT : prModel.P (fun o => M4 o ∨ T4 o) = 1 := by
    simp [prModel, M4, T4, ind_true, ind_false] <;> grind
  have hH : prModel.P H4 = 1/2 := by
    simp [prModel, H4, ind_true, ind_false] <;> grind
  have hHMT : prModel.P (fun o => H4 o ∧ (M4 o ∨ T4 o)) = 1/2 := by
    simp [prModel, H4, M4, T4, ind_true, ind_false] <;> grind
  refine ⟨hall, hMT, hH, ?_⟩
  unfold Measure.cond; rw [hHMT, hMT]; grind

/-! ## "What is special at the waking"

"[M] and [T] can both take place, and on tails both do. So in Pr they are not a partition, and
the two ratios of (2) leave heads at 1/2. The two cells of pi, a and b, cannot both take place.
They are a partition, (4), and the two ratios of (3) give heads 1/3." -/
theorem not_a_partition_in_pr :
    (∀ o, ¬ H4 o → M4 o ∧ T4 o) ∧
    prModel.P (fun o => M4 o ∧ T4 o) = 1/2 ∧
    prModel.cond H4 M4 = 1/3 ∧ prModel.cond H4 T4 = 1/3 ∧
    prModel.P H4 = 1/2 := by
  have h1 : ∀ o, ¬ H4 o → M4 o ∧ T4 o := by intro o; cases o <;> simp [H4, M4, T4]
  have hMT : prModel.P (fun o => M4 o ∧ T4 o) = 1/2 := by
    simp [prModel, M4, T4, ind_true, ind_false] <;> grind
  have hM : prModel.P M4 = 3/4 := by simp [prModel, M4, ind_true, ind_false] <;> grind
  have hT : prModel.P T4 = 3/4 := by simp [prModel, T4, ind_true, ind_false] <;> grind
  have hHM : prModel.P (fun o => H4 o ∧ M4 o) = 1/4 := by
    simp [prModel, H4, M4, ind_true, ind_false] <;> grind
  have hHT : prModel.P (fun o => H4 o ∧ T4 o) = 1/4 := by
    simp [prModel, H4, T4, ind_true, ind_false] <;> grind
  have hH : prModel.P H4 = 1/2 := by simp [prModel, H4, ind_true, ind_false] <;> grind
  refine ⟨h1, hMT, ?_, ?_, hH⟩
  · unfold Measure.cond; rw [hHM, hM]; grind
  · unfold Measure.cond; rw [hHT, hT]; grind

theorem cells_are_a_partition (q : Rat) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ pt, ¬ (apt pt ∧ bpt pt)) ∧ (∀ pt, apt pt ∨ bpt pt) ∧
    (piModel q hq0 hq1).P apt = q ∧ (piModel q hq0 hq1).P bpt = 1 - q ∧
    (piModel q hq0 hq1).P (fun pt => Hpt pt ∧ apt pt) = 1/3 * (piModel q hq0 hq1).P apt ∧
    (piModel q hq0 hq1).P (fun pt => Hpt pt ∧ bpt pt) = 1/3 * (piModel q hq0 hq1).P bpt ∧
    (piModel q hq0 hq1).P Hpt = 1/3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pt; cases pt <;> simp [apt, bpt]
  · intro pt; cases pt <;> simp [apt, bpt]
  · simp [piModel, apt, ind_true, ind_false] <;> grind
  · simp [piModel, bpt, ind_true, ind_false] <;> grind
  · simp [piModel, Hpt, apt, ind_true, ind_false] <;> grind
  · simp [piModel, Hpt, bpt, ind_true, ind_false] <;> grind
  · simp [piModel, Hpt, ind_true, ind_false] <;> grind

/-! ## "By waking, you have not ruled out any possibility."

"(Each of the four outcomes of (1) has 1/3 in at least one of the two cells of pi, and both cells
are possible, so no outcome is ruled out. So an event of the recording's algebra that is certain
at the waking takes place on all four outcomes, and it has the value 1 in Pr too.)" -/

/-- Each outcome, read at a waking, with its value in each cell and in `pi`. In the cell `a` the
    outcomes R1, R3, R4 have a third of the cell each, in `b` the outcomes R2, R3, R4. Both cells
    have positive value, and so does every outcome. -/
theorem no_outcome_ruled_out (q : Rat) (hq0 : 0 < q) (hq1 : q < 1) :
    (piModel q hq0 hq1).P (fun pt => out pt = .R1 ∧ apt pt) = 1/3 * (piModel q hq0 hq1).P apt ∧
    (piModel q hq0 hq1).P (fun pt => out pt = .R3 ∧ apt pt) = 1/3 * (piModel q hq0 hq1).P apt ∧
    (piModel q hq0 hq1).P (fun pt => out pt = .R4 ∧ apt pt) = 1/3 * (piModel q hq0 hq1).P apt ∧
    (piModel q hq0 hq1).P (fun pt => out pt = .R2 ∧ bpt pt) = 1/3 * (piModel q hq0 hq1).P bpt ∧
    (piModel q hq0 hq1).P (fun pt => out pt = .R3 ∧ bpt pt) = 1/3 * (piModel q hq0 hq1).P bpt ∧
    (piModel q hq0 hq1).P (fun pt => out pt = .R4 ∧ bpt pt) = 1/3 * (piModel q hq0 hq1).P bpt ∧
    0 < (piModel q hq0 hq1).P apt ∧ 0 < (piModel q hq0 hq1).P bpt ∧
    0 < (piModel q hq0 hq1).P (fun pt => out pt = .R1) ∧
    0 < (piModel q hq0 hq1).P (fun pt => out pt = .R2) ∧
    0 < (piModel q hq0 hq1).P (fun pt => out pt = .R3) ∧
    0 < (piModel q hq0 hq1).P (fun pt => out pt = .R4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [piModel, out, apt, bpt, ind_true, ind_false] <;> grind

/-- An event of the recording's algebra that is certain at the waking takes place on all four
    outcomes, and it has the value 1 in `Pr` too. So nothing is learned by waking: no event of the
    recording's algebra goes from below 1 to 1. -/
theorem nothing_learned (q : Rat) (hq0 : 0 < q) (hq1 : q < 1) (E : Outcome → Prop)
    (h : (piModel q hq0 hq1).P (fun pt => E (out pt)) = 1) :
    (∀ o, E o) ∧ prModel.P E = 1 := by
  have key : q/3 * ind (E .R1) + (1-q)/3 * ind (E .R2) + q/3 * ind (E .R3)
      + (1-q)/3 * ind (E .R3) + q/3 * ind (E .R4) + (1-q)/3 * ind (E .R4) = 1 := by
    simpa [piModel, out] using h
  have all : ind (E .R1) = 1 ∧ ind (E .R2) = 1 ∧ ind (E .R3) = 1 ∧ ind (E .R4) = 1 := by
    rcases ind_cases (E .R1) with h1 | h1 <;> rcases ind_cases (E .R2) with h2 | h2 <;>
    rcases ind_cases (E .R3) with h3 | h3 <;> rcases ind_cases (E .R4) with h4 | h4 <;>
    rw [h1, h2, h3, h4] at key <;> grind
  obtain ⟨e1, e2, e3, e4⟩ := all
  refine ⟨?_, ?_⟩
  · intro o
    cases o
    · exact ind_eq_one e1
    · exact ind_eq_one e2
    · exact ind_eq_one e3
    · exact ind_eq_one e4
  · simp only [prModel, e1, e2, e3, e4]; grind

/-- Display (N) for any measure. Let `m` be any standard measure on the six points in which the
    events below are in the algebra and each of the four outcomes has a positive value. Then an
    event `E` of the recording's algebra that is certain in `m` takes place on all four outcomes,
    and so has the value 1 in `Pr` too. No value of `m` is used beyond these. -/
theorem nothing_learned_any (m : Measure Point) (E : Outcome → Prop)
    (hE : m.ev (fun pt => E (out pt))) (hO : ∀ o, m.ev (fun pt => out pt = o))
    (pos : ∀ o, 0 < m.P (fun pt => out pt = o))
    (h : m.P (fun pt => E (out pt)) = 1) :
    (∀ o, E o) ∧ prModel.P E = 1 := by
  have hall : ∀ o, E o := by
    intro o
    apply Classical.byContradiction
    intro hn
    have hnE := m.ev_not hE
    have c1 := m.add hE hnE (fun ω hh => hh.2 hh.1)
    have t1 : (fun pt => E (out pt) ∨ ¬ E (out pt)) = (fun _ : Point => True) := by
      funext pt; exact propext ⟨fun _ => trivial, fun _ => Classical.em _⟩
    rw [t1, m.total, h] at c1
    have hR := m.ev_and hnE (m.ev_not (hO o))
    have c2 := m.add (hO o) hR (fun ω hh => hh.2.2 hh.1)
    have t2 : (fun pt => out pt = o ∨ (¬ E (out pt) ∧ ¬ out pt = o))
        = (fun pt => ¬ E (out pt)) := by
      funext pt
      refine propext ⟨?_, ?_⟩
      · intro hh
        cases hh with
        | inl e => rw [e]; exact hn
        | inr e => exact e.1
      · intro hh
        cases Classical.em (out pt = o) with
        | inl e => exact Or.inl e
        | inr e => exact Or.inr ⟨hh, e⟩
    rw [t2] at c2
    have n1 := m.nonneg hR
    have p1 := pos o
    grind
  refine ⟨hall, ?_⟩
  have e1 : E .R1 := hall _
  have e2 : E .R2 := hall _
  have e3 : E .R3 := hall _
  have e4 : E .R4 := hall _
  simp only [prModel, e1, e2, e3, e4, ind_true]; grind

/-- The no-update lemma: "Relative to the same recording, then, two situations, the earlier time
    and the waking, have two different probabilities for heads, with nothing learned between
    them."
    Statement: heads has 1/2 in `Pr` and 1/3 in `pi`, and for every event `E` of the recording's
    algebra that is certain at the waking, `Pr(H | E)` is 1/2, which is not `pi(H)`.
    Choice: "nothing learned" is written as `nothing_learned` above, every event of the
    recording's algebra that is certain at the waking has the value 1 in `Pr` too. -/
theorem no_update (q : Rat) (hq0 : 0 < q) (hq1 : q < 1) (E : Outcome → Prop)
    (h : (piModel q hq0 hq1).P (fun pt => E (out pt)) = 1) :
    prModel.cond H4 E = 1/2 ∧ (piModel q hq0 hq1).P Hpt = 1/3 ∧
    prModel.cond H4 E ≠ (piModel q hq0 hq1).P Hpt := by
  obtain ⟨hall, hP⟩ := nothing_learned q hq0 hq1 E h
  have hfun : (fun o => H4 o ∧ E o) = H4 := by
    funext o; simp [hall o]
  have hH : prModel.P H4 = 1/2 := by simp [prModel, H4, ind_true, ind_false] <;> grind
  have hc : prModel.cond H4 E = 1/2 := by
    unfold Measure.cond; rw [hfun, hH, hP]; grind
  have hpi : (piModel q hq0 hq1).P Hpt = 1/3 := by
    simp [piModel, Hpt, ind_true, ind_false] <;> grind
  refine ⟨hc, hpi, ?_⟩
  rw [hc, hpi]; grind

end NoUpdate

#print axioms NoUpdate.lift_agrees
#print axioms NoUpdate.earlier_time
#print axioms NoUpdate.not_a_partition_in_pr
#print axioms NoUpdate.cells_are_a_partition
#print axioms NoUpdate.no_outcome_ruled_out
#print axioms NoUpdate.nothing_learned
#print axioms NoUpdate.nothing_learned_any
#print axioms NoUpdate.no_update
