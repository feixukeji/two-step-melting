import Melting.Upper.PeriodBound
import Melting.Upper.Remaining

/-! The analytic translation argument with the original denominator. -/
noncomputable section
open Orientation MeasureTheory Real
namespace Melting.Upper.Gaussian

variable {Λ : Region} {κ K t : ℝ} {n m L : ℕ}

/-- The truncated weight is recorded without the Gaussian or source phase.
A bound depending on the volume is enough away from the final contour. -/
structure Approximation (κ t : ℝ) (n : ℕ) (U : BondArray Λ) (ε b : ℝ)
    (V : ℂ → BondArray Λ → ℂ) : Prop where
  meas : ∀ z ∈ disk, AEStronglyMeasurable (V z) volume
  holo : ∀ Y, DifferentiableOn ℂ (fun z => V z Y) disk
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ disk, ∀ Y, ‖V z Y‖ ≤ B
  real : ∀ r : ℝ, (r:ℂ) ∈ disk → ∀ Y, V r Y = V 0 (r • U + Y)
  tail : ∀ Y, ‖(Wreal κ t n Y:ℂ) - V 0 Y‖ ≤ ε * Wreal κ t n Y
  cost : ∀ Y, ‖V Complex.I Y‖ ≤ exp b * Wreal κ t n Y

variable {U : BondArray Λ} {V : ℂ → BondArray Λ → ℂ} {ε b : ℝ}

theorem Approximation.translate (H : Approximation κ t n U ε b V)
    (ht : 0 < t) (G : BondArray Λ →ₗ[ℝ] ℝ) :
    Translate volume (fun z Y => gaussianLine t G U z Y * V z Y) := by
  obtain ⟨B,hB,hm⟩ := H.bounded
  refine ⟨fun z h => (gaussianLine_meas t G U z).aestronglyMeasurable.mul (H.meas z h),
    fun y => DifferentiableOn.mul ?_ (H.holo y),?_,?_⟩
  · unfold gaussianLine; fun_prop
  · refine ⟨_,((prior_integrable Λ ht).const_mul (exp (12*prior t U+2*|G U|))).mul_const B,?_⟩
    intro z hz y
    rw [norm_mul]
    exact mul_le_mul (gaussian_domination _ _ _ _ _ (prior_nonneg ht _) (linear_bound ht U y)
      (prior_nonneg ht _) hz) (hm z hz y) (norm_nonneg _) (by positivity)
  · refine Translate.by_shift (F := fun z Y => gaussianLine t G U z Y * V z Y) ?_
    intro r hr
    refine ⟨r • U,fun Y => ?_⟩
    rw [H.real r hr,gaussianLine_real]
    simp [gaussianLine,phase,mul_comm,Complex.exp_add]

theorem Approximation.integral (H : Approximation κ t n U ε b V)
    (ht : 0 < t) (hk : 1 ≤ κ) (hn : 0 < n) (G : BondArray Λ →ₗ[ℝ] ℝ) :
    ‖∫ Y, (marginal κ t n Y:ℂ) * phase (G Y)‖ / (∫ Y : BondArray Λ, marginal κ t n Y) ≤
      ε + exp (prior t U - G U + b) := by
  let f := fun Y => (full κ t n Y:ℂ) * phase (G Y)
  have hm : Measurable (fun Y => phase (G Y)) := by
    have := G.continuous_of_finiteDimensional; unfold phase; fun_prop
  have hi : Integrable f := by
    have h := full_integrable hk ht n Λ
    refine h.norm.mono' (h.ofReal.aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun Y => ?_)
    rw [show f Y = _ from rfl,norm_mul,phase_norm,mul_one,Complex.norm_real]
  have he : (fun Y => (marginal κ t n Y:ℂ) * phase (G Y)) =ᵐ[volume] f := by
    filter_upwards [full_ae hk ht n Λ] with Y h
    dsimp [f]
    rw [h]
  rw [integral_congr_ae he,integral_congr_ae (full_ae hk ht n Λ)]
  apply (H.translate ht G).estimate hi (full_integrable hk ht n Λ) (full_pos hk ht hn Λ)
  · intro Y
    have h0 : gaussianLine t G U 0 Y = (exp (-prior t Y):ℂ)*phase (G Y) := by
      simpa using gaussianLine_real t G U Y 0
    have hh : f Y - gaussianLine t G U 0 Y * V 0 Y =
        (exp (-prior t Y):ℂ)*phase (G Y)*((Wreal κ t n Y:ℂ)-V 0 Y) := by
      rw [h0]; unfold f full; push_cast; ring
    rw [hh,norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (exp_pos _),full,mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (H.tail Y) (exp_nonneg _)
  · intro Y
    rw [norm_mul,gaussianLine,gaussian_shift_norm]
    apply (mul_le_mul_of_nonneg_left (H.cost Y) (by positivity)).trans
    exact le_of_eq (by rw [exp_add]; unfold full; ring)

def shiftGain (L m : ℕ) (α s : ℝ) :=
  |α| * s/L * log ((m:ℝ)/10/Upper.inner m)

theorem approx_bound (ht : 0 < t) (hL : 0 < L) (hk : 1 ≤ 1+K)
    {α s a : ℝ} {U : Field m} {V : ℂ → Field m → ℂ}
    (H : Approximation (1+K) t (L^2) U ((m:ℝ)^(-(10:ℝ))) b V)
    (hc : prior t U + b ≤ a*s^2*(1+log m))
    (hg : shiftGain L m α s ≤ source (hex m) (α/L) U) :
    cAng L m (gamma t) K α ≤ exp (t*(α/L)^2) *
      ((m:ℝ)^(-(10:ℝ)) + exp (-(|α| *s/L)*log ((m:ℝ)/10/Upper.inner m)+a*s^2*(1+log m))) := by
  let G := source (hex m) (α/L)
  have hn : 0 < L^2 := by positivity
  have hp := marginal_pos (hex m) hk ht hn
  obtain ⟨r,_,hr,he⟩ := smoothchar (m := m) (α := α) hk ht hL
  rw [he,mul_div_assoc]
  have h1 := H.integral ht hk hn G
  have h2 : prior t U - G U + b ≤
      -(|α| *s/L)*log ((m:ℝ)/10/Upper.inner m) + a*s^2*(1+log m) := by
    unfold shiftGain at hg
    unfold G
    linarith
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Complex.re_le_norm _) hp.le) (exp_nonneg _)).trans
  exact mul_le_mul (exp_monotone hr) (h1.trans (add_le_add_right (exp_monotone h2) _))
    (div_nonneg (norm_nonneg _) hp.le) (exp_nonneg _)

end Melting.Upper.Gaussian

namespace Melting
open Upper Upper.Gaussian Real

def Truncation : Prop :=
  ∀ K₀ t C : ℝ, 0 < K₀ → ∀ L : ℕ, 0 < L → Parameters (1+K₀) t C (L^2) →
    ∀ K, 0 < K → K ≤ K₀ → ∀ α, α ≠ 0 →
    ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧ ∀ s : ℝ, 0 < s → s ≤ ε →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (U : Field m) (V : ℂ → Field m → ℂ) (b : ℝ),
        Approximation (1+K) t (L^2) U ((m:ℝ)^(-(10:ℝ))) b V ∧
        prior t U + b ≤ A*s^2*(1+log m) ∧ shiftGain L m α s ≤ source (hex m) (α/L) U

theorem angular_of_truncation (h : Truncation) : AngularBlock := by
  intro K₀ t C h₀ L hL H K hk hK α ha
  obtain ⟨A,ε,hA,he,h⟩ := h K₀ t C h₀ L hL H K hk hK α ha
  refine ⟨exp (t*(α/L)^2),A,ε,exp_pos _,hA,he,?_⟩
  intro s hs hu
  obtain ⟨m₀,h⟩ := h s hs hu
  refine ⟨m₀,?_⟩
  intro m hm
  obtain ⟨U,V,b,hv,hc,hg⟩ := h m hm
  exact approx_bound H.ht hL (by linarith : 1 ≤ 1+K) hv hc hg

theorem u_of_truncation (pin : BlockComparison) (h : Truncation) : U :=
  u_of_comparison_and_shift pin (angular_of_truncation h)

end Melting
