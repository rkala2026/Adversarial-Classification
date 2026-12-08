import Project.ErrorRates
set_option linter.style.header false

/-! Section 6: the reported maxout FGSM error goes from 89.4% to 17.9%.
This analysis concerns the two measured rates, NOT a causal treatment
 effect, population generalization, or a common fixed attack dataset. -/

noncomputable section

namespace MLScience

abbrev TrainingSetting : Setting where
  Model := Rate × Rate
  Obs := ℝ × ℝ

def trainingExperiment : Experiment TrainingSetting := fun m =>
  {o | |o.1 - m.1.val| ≤ 5 ∧ |o.2 - m.2.val| ≤ 5}

/-- Null hypothesis: the second empirical rate is no smaller. -/
def noImprovement : Hypothesis TrainingSetting := {m | m.1.val ≤ m.2.val}

/-- Alternative candidate hypothesis: the improvement is less than 70 pp. -/
def improvementBelow70pp : Hypothesis TrainingSetting :=
  {m | m.1.val - m.2.val < 7000}

def trainingObservation : TrainingSetting.Obs :=
  (mnistMaxout, mnistAdversariallyTrained)

/-- Every compatible pair implies a decrease of at least 71.4 pp. -/
theorem reported_improvement_lower_bound (m : TrainingSetting.Model)
    (ho : trainingObservation ∈ trainingExperiment m) :
    7140 ≤ m.1.val - m.2.val := by
  change |(8940 : ℝ) - m.1.val| ≤ 5 ∧ |(1790 : ℝ) - m.2.val| ≤ 5 at ho
  have hb := (abs_le.mp ho.1).2
  have ha := (abs_le.mp ho.2).1
  linarith

theorem training_refutes_no_improvement :
    refutes trainingExperiment noImprovement trainingObservation := by
  intro m hm ho
  change m.1.val ≤ m.2.val at hm
  have hb := reported_improvement_lower_bound m ho
  linarith

theorem training_refutes_small_improvement :
    refutes trainingExperiment improvementBelow70pp trainingObservation := by
  intro m hm ho
  change m.1.val - m.2.val < 7000 at hm
  have hb := reported_improvement_lower_bound m ho
  linarith

def rate1790 : Rate := ⟨1790, by constructor <;> norm_num⟩

theorem training_experiment_informative : informative trainingExperiment noImprovement := by
  refine ⟨(rate8940, rate1790), trainingObservation, ?_,
    training_refutes_no_improvement⟩
  change |(8940 : ℝ) - 8940| ≤ 5 ∧ |(1790 : ℝ) - 1790| ≤ 5
  norm_num

end MLScience
