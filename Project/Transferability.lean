import Project.ErrorRates
set_option linter.style.header false

/-! Section 8 of Goodfellow et al. (2015).
An adversarial input is generated against maxout and evaluated on other
classifiers. The rates below are empirical conditional agreement rates,
not population probabilities or measurements of causal mechanisms.
All numbers use basis points; the 5 bp tolerance is a project assumption. -/

noncomputable section

namespace MLScience

/-- First coordinate: maxout/softmax agreement.
Second coordinate: maxout/RBF agreement.
Each comparison is conditional on both models being wrong for the primary
observation. The secondary observation conditions only on maxout being wrong. -/
abbrev Transferability : Setting where
  Model := Rate × Rate
  Obs := ℝ × ℝ

/-- A pair of reported empirical rates, with 5 bp tolerance per reading. -/
def transferExperiment : Experiment Transferability := fun m =>
  {o | |o.1 - m.1.val| ≤ 5 ∧ |o.2 - m.2.val| ≤ 5}

/-- Operational competing hypothesis: softmax agreement is no higher. -/
def noHigherAgreement : Hypothesis Transferability :=
  {m | m.1.val ≤ m.2.val}

/-- Operational prediction consistent with the shared-linearity explanation. -/
def higherAgreement : Hypothesis Transferability :=
  {m | m.1.val > m.2.val}

/-- Conditional on BOTH compared classifiers making a mistake. -/
def transferObservation : Transferability.Obs := (8460, 5430)

/-- Conditional only on the maxout classifier making a mistake. -/
def maxoutWrongObservation : Transferability.Obs := (5460, 1600)

/-- General refutation criterion: the measured gap exceeds twice the tolerance. -/
theorem agreement_gap_refutes (o : Transferability.Obs)
    (hgap : 10 < o.1 - o.2) :
    refutes transferExperiment noHigherAgreement o := by
  intro m hm ho
  change m.1.val ≤ m.2.val at hm
  change |o.1 - m.1.val| ≤ 5 ∧ |o.2 - m.2.val| ≤ 5 at ho
  have h₁ := (abs_le.mp ho.1).2
  have h₂ := (abs_le.mp ho.2).1
  linarith

/-- The 84.6% versus 54.3% result refutes no higher empirical agreement. -/
theorem transfer_refutes_no_higher_agreement :
    refutes transferExperiment noHigherAgreement transferObservation := by
  apply agreement_gap_refutes
  norm_num [transferObservation]

/-- The alternative conditioning gives the same direction of comparison. -/
theorem maxout_wrong_refutes_no_higher_agreement :
    refutes transferExperiment noHigherAgreement maxoutWrongObservation := by
  apply agreement_gap_refutes
  norm_num [maxoutWrongObservation]

/-- The nominal gap is 30.3 pp; every compatible model has at least 30.2 pp. -/
theorem transfer_gap_lower_bound (m : Transferability.Model)
    (ho : transferObservation ∈ transferExperiment m) :
    3020 ≤ m.1.val - m.2.val := by
  change |(8460 : ℝ) - m.1.val| ≤ 5 ∧ |(5430 : ℝ) - m.2.val| ≤ 5 at ho
  have h₁ := (abs_le.mp ho.1).2
  have h₂ := (abs_le.mp ho.2).1
  linarith

/-- Every compatible model satisfies the operational prediction. -/
theorem transfer_observation_implies_higher (m : Transferability.Model)
    (ho : transferObservation ∈ transferExperiment m) :
    m ∈ higherAgreement := by
  change m.2.val < m.1.val
  have h := transfer_gap_lower_bound m ho
  linarith

def rate8460 : Rate := ⟨8460, by constructor <;> norm_num⟩
def rate5430 : Rate := ⟨5430, by constructor <;> norm_num⟩

theorem transfer_informative : informative transferExperiment noHigherAgreement := by
  refine ⟨(rate8460, rate5430), transferObservation, ?_,
    transfer_refutes_no_higher_agreement⟩
  change |(8460 : ℝ) - 8460| ≤ 5 ∧ |(5430 : ℝ) - 5430| ≤ 5
  norm_num

/-- A tie and a 1 bp advantage can have the same reading, so the experiment
is not universally discriminating under the reporting tolerance. -/
theorem transfer_not_discriminating :
    ¬ discriminates transferExperiment noHigherAgreement := by
  apply not_discriminates (m₁ := (rate1000, rate1000))
    (m₂ := (rate1001, rate1000)) (o := ((1000 : ℝ), (1000 : ℝ)))
  · change (1000 : ℝ) ≤ 1000
    norm_num
  · change ¬ ((1001 : ℝ) ≤ 1000)
    norm_num
  · change |(1000 : ℝ) - 1000| ≤ 5 ∧ |(1000 : ℝ) - 1000| ≤ 5
    norm_num
  · change |(1000 : ℝ) - 1001| ≤ 5 ∧ |(1000 : ℝ) - 1000| ≤ 5
    norm_num

end MLScience
