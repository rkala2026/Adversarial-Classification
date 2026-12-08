import Project.Framework
set_option linter.style.header false

/-! Mathematical result from Sections 3–4: the signed vector maximizes a
linear objective over a coordinatewise ε-box. For a nonlinear loss this
proves optimality only for its first-order linearization, not the loss itself. -/

noncomputable section

namespace MLScience

open scoped BigOperators

abbrev Vector (n : ℕ) := Fin n → ℝ

def dot {n : ℕ} (w d : Vector n) : ℝ := ∑ i, w i * d i

def l1 {n : ℕ} (w : Vector n) : ℝ := ∑ i, |w i|

def inBox {n : ℕ} (ε : ℝ) (d : Vector n) : Prop := ∀ i, |d i| ≤ ε

/-- ε times the coordinatewise sign (zero sign is zero). -/
noncomputable def signStep {n : ℕ} (ε : ℝ) (w : Vector n) : Vector n :=
  fun i => if 0 < w i then ε else if w i < 0 then -ε else 0

theorem signStep_inBox {n : ℕ} (ε : ℝ) (w : Vector n) (he : 0 ≤ ε) :
    inBox ε (signStep ε w) := by
  intro i
  by_cases hp : 0 < w i
  · simp [signStep, hp, abs_of_nonneg he]
  · by_cases hn : w i < 0
    · simp [signStep, hp, hn, abs_of_nonneg he]
    · simp [signStep, hp, hn, he]

theorem dot_upper_bound {n : ℕ} (ε : ℝ) (w d : Vector n)
    (hd : inBox ε d) : dot w d ≤ ε * l1 w := by
  unfold dot l1
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    w i * d i ≤ |w i * d i| := le_abs_self _
    _ = |w i| * |d i| := abs_mul _ _
    _ ≤ |w i| * ε := mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)
    _ = ε * |w i| := mul_comm _ _

theorem signStep_attains_bound {n : ℕ} (ε : ℝ) (w : Vector n) :
    dot w (signStep ε w) = ε * l1 w := by
  unfold dot l1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : 0 < w i
  · simp only [signStep, if_pos hp, abs_of_pos hp] <;> ring
  · by_cases hn : w i < 0
    · simp only [signStep, if_neg hp, if_pos hn, abs_of_neg hn] <;> ring
    · have hz : w i = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      simp [signStep, hz]

/-- The linearized loss gain has an attained maximum ε‖w‖₁. -/
theorem fgsm_optimal_linear {n : ℕ} (ε : ℝ) (w : Vector n) (he : 0 ≤ ε) :
    inBox ε (signStep ε w) ∧
      dot w (signStep ε w) = ε * l1 w ∧
      ∀ d : Vector n, inBox ε d → dot w d ≤ dot w (signStep ε w) := by
  refine ⟨signStep_inBox ε w he, signStep_attains_bound ε w, ?_⟩
  intro d hd
  rw [signStep_attains_bound]
  exact dot_upper_bound ε w d hd

/-- A binary classifier with an initially negative score can be pushed
strictly above zero when the attainable linear increase exceeds its margin.
This assumes an unrestricted real input space except for the epsilon box. -/
theorem linear_score_can_cross_boundary {n : ℕ}
    (ε : ℝ) (w : Vector n) (z : ℝ) (he : 0 ≤ ε)
    (hz : z < 0) (hmargin : -z < ε * l1 w) :
    ∃ d : Vector n, inBox ε d ∧ z < 0 ∧ 0 < z + dot w d := by
  refine ⟨signStep ε w, signStep_inBox ε w he, hz, ?_⟩
  rw [signStep_attains_bound]
  linarith

end MLScience
