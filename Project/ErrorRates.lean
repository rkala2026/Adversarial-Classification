import Project.Framework
set_option linter.style.header false

/-! Section 4 of the paper. Use basis points: 100 bp = 1 percentage point.
The 5 bp reporting tolerance is a modeling assumption, not a confidence
interval or an estimate of sampling error. -/

noncomputable section

namespace MLScience

abbrev Rate := {r : ℝ // 0 ≤ r ∧ r ≤ 10000}

abbrev ErrorRateSetting : Setting where
  Model := Rate
  Obs := ℝ

/-- A reported number may differ from the true empirical rate by 5 bp. -/
def measureError : Experiment ErrorRateSetting :=
  fun m => {o | |o - m.val| ≤ 5}

/-- Candidate hypothesis: adversarial test error is at most 10%. -/
def lowError : Hypothesis ErrorRateSetting := {m | m.val ≤ 1000}

-- Section 4 reported rates; these are distinct experimental protocols.
def mnistSoftmax : ℝ := 9990
def mnistMaxout : ℝ := 8940
def cifarMaxout : ℝ := 8715
-- Section 6 reported rate after adversarial training.
def mnistAdversariallyTrained : ℝ := 1790

theorem high_reading_refutes_low_error (o : ℝ) (h : 1005 < o) :
    refutes measureError lowError o := by
  intro m hm ho
  change m.val ≤ 1000 at hm
  change |o - m.val| ≤ 5 at ho
  have hb := (abs_le.mp ho).2
  linarith

theorem softmax_refutes_low_error : refutes measureError lowError mnistSoftmax := by
  apply high_reading_refutes_low_error
  norm_num [mnistSoftmax]

theorem maxout_refutes_low_error : refutes measureError lowError mnistMaxout := by
  apply high_reading_refutes_low_error
  norm_num [mnistMaxout]

theorem cifar_refutes_low_error : refutes measureError lowError cifarMaxout := by
  apply high_reading_refutes_low_error
  norm_num [cifarMaxout]

theorem trained_refutes_low_error :
    refutes measureError lowError mnistAdversariallyTrained := by
  apply high_reading_refutes_low_error
  norm_num [mnistAdversariallyTrained]

def rate8940 : Rate := ⟨8940, by constructor <;> norm_num⟩
def rate1000 : Rate := ⟨1000, by constructor <;> norm_num⟩
def rate1001 : Rate := ⟨1001, by constructor <;> norm_num⟩

theorem error_measurement_informative : informative measureError lowError := by
  refine ⟨rate8940, mnistMaxout, ?_, maxout_refutes_low_error⟩
  change |(8940 : ℝ) - 8940| ≤ 5
  norm_num

theorem boundary_reading_not_refuting : ¬ refutes measureError lowError 1005 := by
  apply not_refutes (m := rate1000)
  · change (1000 : ℝ) ≤ 1000
    norm_num
  · change |(1005 : ℝ) - 1000| ≤ 5
    norm_num

theorem error_measurement_not_discriminating :
    ¬ discriminates measureError lowError := by
  apply not_discriminates (m₁ := rate1000) (m₂ := rate1001) (o := (1000 : ℝ))
  · change (1000 : ℝ) ≤ 1000
    norm_num
  · change ¬ ((1001 : ℝ) ≤ 1000)
    norm_num
  · change |(1000 : ℝ) - 1000| ≤ 5
    norm_num
  · change |(1000 : ℝ) - 1001| ≤ 5
    norm_num

end MLScience
