import Project.ErrorRates
set_option linter.style.header false
/-! Section 9: the authors test whether generative training or model
averaging alone can eliminate adversarial errors. We encode the strong
versions of these claims: zero empirical adversarial error in the tested
protocol. These are counterexamples to a guarantee, not evidence that
all generative or ensemble models must be vulnerable. -/

noncomputable section

namespace MLScience

/-- Strong immunity hypothesis, applied to one specified evaluation. -/
def zeroAdversarialError : Hypothesis ErrorRateSetting := {m | m.val = 0}

/-- A reading above 5 bp contradicts zero empirical error under our tolerance. -/
theorem positive_error_refutes_immunity (o : ℝ) (h : 5 < o) :
    refutes measureError zeroAdversarialError o := by
  intro m hm ho
  change m.val = 0 at hm
  change |o - m.val| ≤ 5 at ho
  have hb := (abs_le.mp ho).2
  linarith

-- Section 9: MNIST, epsilon = 0.25.
def generativeError : ℝ := 9750
def ensembleError : ℝ := 9110
def ensembleTransferError : ℝ := 8790

/-- A generatively trained MP-DBM is a counterexample to guaranteed immunity. -/
theorem generative_refutes_immunity :
    refutes measureError zeroAdversarialError generativeError := by
  apply positive_error_refutes_immunity
  norm_num [generativeError]

/-- The attack generated against the twelve-model ensemble. -/
theorem ensemble_refutes_immunity :
    refutes measureError zeroAdversarialError ensembleError := by
  apply positive_error_refutes_immunity
  norm_num [ensembleError]

/-- The attack generated against only one member of the ensemble. -/
theorem ensemble_transfer_refutes_immunity :
    refutes measureError zeroAdversarialError ensembleTransferError := by
  apply positive_error_refutes_immunity
  norm_num [ensembleTransferError]

/-- The shallow linear softmax model from Section 4 also refutes immunity.
Its vulnerability is evidence against the necessity of extreme nonlinearity,
conditional on the reported architecture, labels and attack protocol. -/
theorem linear_softmax_refutes_immunity :
    refutes measureError zeroAdversarialError mnistSoftmax := by
  apply positive_error_refutes_immunity
  norm_num [mnistSoftmax]

end MLScience
