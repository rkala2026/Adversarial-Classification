import Project.Adversarial
import Project.FGSM
set_option linter.style.header false

/-! Connect the finite Figure 1 example to a general image classifier.
The images and network weights are not included in the paper, so the
perturbation bound and the observed labels are explicit premises. -/

noncomputable section

namespace MLScience

/-- Coordinatewise L∞ perturbation bound in the network's input encoding. -/
def admissibleImage {n : ℕ} (valid : Vector n → Prop) (x : Vector n)
    (ε : ℝ) (z : Vector n) : Prop :=
  valid z ∧ ∀ i, |z i - x i| ≤ ε

def figure1Epsilon : ℝ := 7 / 1000

/-- The published label pair refutes local robustness, conditional on the
actual perturbed image satisfying the stated bound and validity predicate. -/
theorem figure1_conditional_refutation {n : ℕ} (valid : Vector n → Prop)
    (x x' : Vector n) (hadm : admissibleImage valid x figure1Epsilon x') :
    refutes (predictionTest (Class := Label) x x')
      (robustAt (admissibleImage valid x figure1Epsilon) x)
      (Label.panda, Label.gibbon) := by
  exact observed_change_refutes (admissibleImage valid x figure1Epsilon)
    x x' hadm Label.panda Label.gibbon (by decide)

/-- If the classifier really produces the reported pair, it fails the
local robustness hypothesis under the explicit admissibility premise. -/
theorem figure1_classifier_not_robust {n : ℕ} (valid : Vector n → Prop)
    (x x' : Vector n) (f : Vector n → Label)
    (hadm : admissibleImage valid x figure1Epsilon x')
    (hOriginal : f x = Label.panda) (hPerturbed : f x' = Label.gibbon) :
    f ∉ robustAt (admissibleImage valid x figure1Epsilon) x := by
  intro hf
  have ho : (Label.panda, Label.gibbon) ∈ predictionTest x x' f := by
    simp [predictionTest, hOriginal, hPerturbed]
  exact figure1_conditional_refutation valid x x' hadm f hf ho

end MLScience
