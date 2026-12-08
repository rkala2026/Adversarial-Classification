import Project.Framework
set_option linter.style.header false

/-! Figure 1 of Goodfellow, Shlens and Szegedy (ICLR 2015).
First a general classifier theorem; then a finite abstraction for the
scientific-method examples. Predictions are observations, not recomputed. -/

namespace MLScience

section General

variable {Input Class : Type}

/-- Models are arbitrary classifiers; an observation is a pair of labels. -/
abbrev ClassifierSetting (Input Class : Type) : Setting where
  Model := Input → Class
  Obs := Class × Class

/-- Test the classifier at a fixed input and its perturbation. -/
def predictionTest (x x' : Input) : Experiment (ClassifierSetting Input Class) :=
  fun f => {(f x, f x')}

/-- Local robustness over every input declared admissible near x. -/
def robustAt (admissible : Input → Prop) (x : Input) :
    Hypothesis (ClassifierSetting Input Class) :=
  {f | ∀ z, admissible z → f x = f z}

/-- A label change at an admissible perturbation refutes local robustness. -/
theorem observed_change_refutes (admissible : Input → Prop) (x x' : Input)
    (hadm : admissible x') (a b : Class) (hne : a ≠ b) :
    refutes (predictionTest (Class := Class) x x')
      (robustAt admissible x) (a, b) := by
  intro f hf ho
  change (∀ z, admissible z → f x = f z) at hf
  have hp : (a, b) = (f x, f x') := by
    simpa only [predictionTest, Set.mem_singleton_iff] using ho
  exact hne ((congrArg Prod.fst hp).trans
    ((hf x' hadm).trans (congrArg Prod.snd hp).symm))

end General

inductive Label where
  | panda
  | gibbon
  | other
  deriving DecidableEq, Repr

/-- A toy model records predictions on x, x₁ and x₂. x₁ is the
reported perturbed image, and x₂ is a hypothetical additional test. -/
abbrev NeuralNetwork : Setting where
  Model := Label × Label × Label
  Obs := Label × Label

/-- The Figure 1 experiment tests x and x₁ only. -/
def adversarialTest : Experiment NeuralNetwork :=
  fun m => {(m.1, m.2.1)}

/-- Robustness on the three abstract inputs, not on every possible image. -/
def isRobust : Hypothesis NeuralNetwork :=
  {m | m.1 = m.2.1 ∧ m.1 = m.2.2}

/-- Paper, Figure 1: panda at 57.7%, gibbon at 99.3%; ε = 0.007. -/
def figure1Observation : NeuralNetwork.Obs := (.panda, .gibbon)

def robustModel : NeuralNetwork.Model := (.panda, .panda, .panda)
def hiddenFailure : NeuralNetwork.Model := (.panda, .panda, .gibbon)
def observedFailure : NeuralNetwork.Model := (.panda, .gibbon, .panda)

theorem figure1_refutes_robustness :
    refutes adversarialTest isRobust figure1Observation := by
  intro m hm ho
  change m.1 = m.2.1 ∧ m.1 = m.2.2 at hm
  have hp : (Label.panda, Label.gibbon) = (m.1, m.2.1) := by
    simpa only [figure1Observation, adversarialTest, Set.mem_singleton_iff] using ho
  have he : Label.panda = Label.gibbon :=
    (congrArg Prod.fst hp).trans (hm.1.trans (congrArg Prod.snd hp).symm)
  cases he

theorem same_label_does_not_refute :
    ¬ refutes adversarialTest isRobust (Label.panda, Label.panda) := by
  apply not_refutes (m := robustModel)
  · change Label.panda = Label.panda ∧ Label.panda = Label.panda
    exact ⟨rfl, rfl⟩
  · simp [adversarialTest, robustModel]

theorem adversarialTest_informative : informative adversarialTest isRobust := by
  refine ⟨observedFailure, figure1Observation, ?_, figure1_refutes_robustness⟩
  simp [adversarialTest, observedFailure, figure1Observation]

theorem adversarialTest_not_discriminating :
    ¬ discriminates adversarialTest isRobust := by
  apply not_discriminates (m₁ := robustModel) (m₂ := hiddenFailure)
    (o := (Label.panda, Label.panda))
  · change Label.panda = Label.panda ∧ Label.panda = Label.panda
    exact ⟨rfl, rfl⟩
  · change ¬ (Label.panda = Label.panda ∧ Label.panda = Label.gibbon)
    simp
  · simp [adversarialTest, robustModel]
  · simp [adversarialTest, hiddenFailure]

end MLScience
