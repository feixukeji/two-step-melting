import Orientation.Joint.Tests

/-! Unconditional low-temperature bounds in finite volume. -/
noncomputable section
open Real
namespace Orientation

/-- Full-extension comparison, simultaneously for wrapped edge differences
and the Lipschitz cost on active face centers. -/
theorem joint_characteristic :
    ∃ a T : ℝ, 0 < a ∧ 0 < T ∧
    ∀ w₀ w, admissibleCore w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ Λ : Region, Λ.Nonempty → ∀ s h H, phaseBudget Λ h H →
      exp (-(1/β * extensionCost Λ s + 10800 * exp (-a * min 1 w₀ * β)/2 * H)) ≤
        gibbs Λ w β (fun z => cos (jointObs Λ s h z)) := by
  obtain ⟨k,hk⟩ := Joint.exists_wide
  exact Joint.comparison_of_tests k Joint.stressConstant Joint.stressConstant_pos
    (Joint.simultaneous hk)

theorem joint_conclusions :
    Concentration ∧ LipConcentration ∧ WrappedConcentration ∧ FiniteVolume := by
  obtain ⟨k,hk⟩ := Joint.exists_wide
  exact Joint.conclusions_of_tests k Joint.stressConstant Joint.stressConstant_pos
    (Joint.simultaneous hk)

/-- Joint characteristic-function estimate for the full sampled extension. -/
theorem concentration : Concentration := joint_conclusions.1

/-- Lipschitz variance estimate on the actual active face centers. -/
theorem lip_concentration :
    ∃ a A T : ℝ, 0 < a ∧ 0 < A ∧ 0 < T ∧
      ∀ w₀ w, admissibleCore w₀ w → ∀ β : ℝ, T ≤ min 1 w₀ * β →
      ∀ Λ : Region, Λ.Nonempty →
        LipVariance Λ (gibbs Λ w β) (A * exp (-a * min 1 w₀ * β)) :=
  joint_conclusions.2.1

/-- Joint estimate allowing an independent reciprocal shift on every edge. -/
theorem wrapped_concentration :
    ∃ K C₀ : ℝ, 0 < K ∧ 0 < C₀ ∧
      ∀ w₀ w, admissibleCore w₀ w → let l := min 1 w₀
      ∀ β : ℝ, C₀ * l⁻¹ * log (2/l) ≤ β →
      ∀ Λ : Region, Λ.Nonempty → WrappedJoint Λ (gibbs Λ w β) K β :=
  joint_conclusions.2.2.1

/-- The first conjunct under the physical quantifiers of Theorem1. -/
theorem finite_volume :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ K : Prefactor, (∀ δ v, 0 < K δ v) ∧
    ∀ w₀ : ℝ, ∀ w : Core, admissibleCore w₀ w →
    let l := min 1 w₀
    ∀ β : ℝ, C₀ * l⁻¹ * log (2/l) ≤ β →
    let ε := C * exp (-c*l*β)
    ∀ Λ : Region, Λ.Nonempty →
      let E := gibbs Λ w β
      Normalized Λ w β ∧ EdgeBound E C β ∧ OrientationBound E C β ∧
      ChargeBound E ε ∧ SpectrumBound Λ E C ε ∧
      PositionBound E C c β K (clearance Λ) ∧ Response Λ w β C ε :=
  joint_conclusions.2.2.2

end Orientation
