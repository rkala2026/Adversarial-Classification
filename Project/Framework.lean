import Mathlib
set_option linter.style.header false

/-! The set-valued scientific-method framework from Eric Klavins's
PIMS 2026 short course, slides 3–13. See README for attribution.
Definitions are retained; proofs are written explicitly for this project. -/

namespace MLScience


structure Setting.{u, v} where
  Model : Type u
  Obs : Type v

def Experiment (S : Setting) := S.Model → Set S.Obs
abbrev Hypothesis (S : Setting) := Set S.Model

def refutes {S : Setting} (E : Experiment S) (H : Hypothesis S)
    (o : S.Obs) : Prop :=
  ∀ m ∈ H, o ∉ E m

theorem not_refutes {S : Setting} {E : Experiment S} {H : Hypothesis S}
    {m : S.Model} {o : S.Obs} (hm : m ∈ H) (ho : o ∈ E m) :
    ¬ refutes E H o := by
  intro h
  exact h m hm ho

def informative {S : Setting} (E : Experiment S) (H : Hypothesis S) : Prop :=
  ∃ m, ∃ o ∈ E m, refutes E H o

def discriminates {S : Setting} (E : Experiment S) (H : Hypothesis S) : Prop :=
  ∀ m₁ ∈ H, ∀ m₂ ∉ H, E m₁ ∩ E m₂ = ∅

theorem not_discriminates {S : Setting} {E : Experiment S} {H : Hypothesis S}
    {m₁ m₂ : S.Model} {o : S.Obs} (h₁ : m₁ ∈ H) (h₂ : m₂ ∉ H)
    (ho₁ : o ∈ E m₁) (ho₂ : o ∈ E m₂) : ¬ discriminates E H := by
  intro h
  have ho : o ∈ E m₁ ∩ E m₂ := ⟨ho₁, ho₂⟩
  rw [h m₁ h₁ m₂ h₂] at ho
  exact ho

@[simp] theorem discriminates_iff {S : Setting} {E : Experiment S}
    {H : Hypothesis S} :
    discriminates E H ↔
      ∀ m₁ ∈ H, ∀ m₂ ∉ H, ∀ o ∈ E m₁, o ∉ E m₂ := by
  constructor
  · intro h m₁ h₁ m₂ h₂ o ho₁ ho₂
    exact not_discriminates h₁ h₂ ho₁ ho₂ h
  · intro h m₁ h₁ m₂ h₂
    ext o
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false]
    exact ⟨fun ho => h m₁ h₁ m₂ h₂ o ho.1 ho.2, False.elim⟩

theorem discriminates_implies_informative {S : Setting}
    {E : Experiment S} {H : Hypothesis S} (hd : discriminates E H)
    (hw : ∃ m ∉ H, (E m).Nonempty) : informative E H := by
  obtain ⟨m, hm, o, ho⟩ := hw
  refine ⟨m, o, ho, ?_⟩
  intro m' hm' ho'
  exact (discriminates_iff.mp hd) m' hm' m hm o ho' ho

end MLScience
