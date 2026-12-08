import Project.Adversarial
set_option linter.style.header false

/-! Original extension: compare partial testing with full testing on the
finite model. Full coverage here does NOT certify real-world robustness. -/

namespace MLScience

/-- Combine two experiments with independent admissible outcomes. -/
abbrev JointSetting (S : Setting) : Setting where
  Model := S.Model
  Obs := S.Obs × S.Obs

def combineTests {S : Setting} (E₁ E₂ : Experiment S) :
    Experiment (JointSetting S) :=
  fun m => {o | o.1 ∈ E₁ m ∧ o.2 ∈ E₂ m}

/-- A combined observation retains any refutation from its first test. -/
theorem combined_refutes_left {S : Setting} (E₁ E₂ : Experiment S)
    (H : Hypothesis S) (o₁ o₂ : S.Obs) (h : refutes E₁ H o₁) :
    refutes (combineTests E₁ E₂) H (o₁, o₂) := by
  intro m hm ho
  change o₁ ∈ E₁ m ∧ o₂ ∈ E₂ m at ho
  exact h m hm ho.1

/-- Test x and the second perturbation x₂. -/
def secondTest : Experiment NeuralNetwork := fun m => {(m.1, m.2.2)}

def fullTest : Experiment (JointSetting NeuralNetwork) :=
  combineTests adversarialTest secondTest

/-- Any shared full observation determines
    the whole three-label model. -/
theorem fullTest_separates_models
    (m₁ m₂ : NeuralNetwork.Model)
    (o : (JointSetting NeuralNetwork).Obs)
    (h₁ : o ∈ fullTest m₁)
    (h₂ : o ∈ fullTest m₂) : m₁ = m₂ := by
  change o.1 ∈ adversarialTest m₁ ∧
    o.2 ∈ secondTest m₁ at h₁
  change o.1 ∈ adversarialTest m₂ ∧
    o.2 ∈ secondTest m₂ at h₂
  have a₁ : o.1 = (m₁.1, m₁.2.1) := by
    simpa only [adversarialTest,
      Set.mem_singleton_iff] using h₁.1
  have a₂ : o.1 = (m₂.1, m₂.2.1) := by
    simpa only [adversarialTest,
      Set.mem_singleton_iff] using h₂.1
  have b₁ : o.2 = (m₁.1, m₁.2.2) := by
    simpa only [secondTest,
      Set.mem_singleton_iff] using h₁.2
  have b₂ : o.2 = (m₂.1, m₂.2.2) := by
    simpa only [secondTest,
      Set.mem_singleton_iff] using h₂.2
  have a := a₁.symm.trans a₂
  have b := b₁.symm.trans b₂
  have ha := Prod.mk.inj a
  have hb := Prod.mk.inj b
  exact Prod.ext ha.1 (Prod.ext ha.2 hb.2)

theorem fullTest_discriminates : discriminates fullTest isRobust := by
  apply discriminates_iff.mpr
  intro m₁ hm₁ m₂ hm₂ o ho₁ ho₂
  have he := fullTest_separates_models m₁ m₂ o ho₁ ho₂
  exact hm₂ (he ▸ hm₁)

theorem fullTest_informative : informative fullTest isRobust := by
  apply discriminates_implies_informative fullTest_discriminates
  refine ⟨hiddenFailure, ?_, ((Label.panda, Label.panda),
    (Label.panda, Label.gibbon)), ?_⟩
  · change ¬ (Label.panda = Label.panda ∧ Label.panda = Label.gibbon)
    simp
  · change (Label.panda, Label.panda) ∈ adversarialTest hiddenFailure ∧
      (Label.panda, Label.gibbon) ∈ secondTest hiddenFailure
    simp [adversarialTest, secondTest, hiddenFailure]

end MLScience
