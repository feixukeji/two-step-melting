import Melting.Fine.Scalar.Averaging

/-! Vanishing oscillation of the infinite-volume scalar response. -/
namespace Melting.Fine

theorem oscillation : ∀ w : ℝ, 0 < w → ∃ b : ℝ, 0 < b ∧
    ∀ β : ℝ, 0 < β → β ≤ b → VanishingOscillation w β := by
  intro w hw
  obtain ⟨b,hb,h⟩ := Scalar.Gas.warm_exists hw
  refine ⟨b,hb,fun β hβ hu => ?_⟩
  obtain ⟨r,L,hr⟩ := h β hβ hu
  exact Scalar.vanishing hr

end Melting.Fine
