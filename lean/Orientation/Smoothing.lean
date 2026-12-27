import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-! Gaussian averaging along a real displacement direction. -/
noncomputable section
open MeasureTheory Real
namespace Orientation

lemma gaussian_wave {b : ℝ} (hb : 0 < b) (a l r : ℝ) :
    (∫ t : ℝ, exp (-b*t^2 + a*t) * cos (l*t+r)) ≤
      exp (-(l^2)/(4*b)) * ∫ t : ℝ, exp (-b*t^2 + a*t) := by
  let z : ℝ → ℂ := fun t => (-b:ℂ)*(t:ℂ)^2 + ((a:ℂ)+l*Complex.I)*t + r*Complex.I
  have he (t : ℝ) : (Complex.exp (z t)).re = exp (-b*t^2 + a*t) * cos (l*t+r) := by
    rw [Complex.exp_re]
    simp [z,Complex.mul_re,Complex.mul_im,pow_two]
  have hn : (-(b:ℂ)).re < 0 := by simpa
  have hi : Integrable (fun t : ℝ => Complex.exp (z t)) :=
    integrable_cexp_quadratic' hn _ _
  have hr := integral_re hi
  simp only [RCLike.re_to_complex,he] at hr
  rw [hr]
  apply le_trans (Complex.re_le_norm _)
  have h₀ : (↑(∫ t : ℝ, exp (-b*t^2+a*t)) : ℂ) =
      (↑π / -(-(b:ℂ))) ^ (1/2:ℂ) * Complex.exp (0 - (a:ℂ)^2/(4*(-b:ℂ))) := by
    rw [← integral_cexp_quadratic hn (a:ℂ) 0,← integral_complex_ofReal]
    simp
  have h₁ := congrArg norm h₀
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (integral_nonneg (fun _ => exp_nonneg _))] at h₁
  unfold z
  rw [integral_cexp_quadratic hn,h₁,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,
    mul_left_comm,← exp_add]
  have eq : (4:ℂ)* -↑b = ↑(4 * -b) := by push_cast; rfl
  rw [eq,Complex.sub_re,Complex.sub_re,Complex.div_ofReal_re,Complex.div_ofReal_re]
  simp [pow_two]
  apply le_of_eq
  congr 2
  ring

/-- If the translated density has fixed total mass and fixed cosine integral,
the expectation is bounded by a one-dimensional Gaussian characteristic function.
No parametrization of the gauge classes is needed. -/
theorem smooth_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ρ : ℝ → Ω → ℝ) (φ : Ω → ℝ) (a : Ω → ℝ) (l b B Z M : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hZ : 0 < Z)
    (hρ : Measurable (Function.uncurry ρ)) (hφ : Measurable φ)
    (hn : ∀ t p, 0 ≤ ρ t p) (hi : ∀ t, Integrable (ρ t) μ)
    (hz : ∀ t, (∫ p, ρ t p ∂μ) = Z)
    (hm : ∀ t, (∫ p, ρ t p * cos (l*t+φ p) ∂μ) = M)
    (hq : ∀ t p, exp (-b*t^2) * ρ t p = ρ 0 p * exp (-B*t^2 + a p*t)) :
    M / Z ≤ exp (-(l^2)/(4*B)) := by
  let U := fun (t : ℝ) p => exp (-b*t^2) * ρ t p
  let V := fun (t : ℝ) p => U t p * cos (l*t+φ p)
  have hU (t : ℝ) : (∫ p, U t p ∂μ) = exp (-b*t^2) * Z := by
    rw [show U t = fun p => exp (-b*t^2) * ρ t p from rfl,integral_const_mul,hz]
  have hV (t : ℝ) : (∫ p, V t p ∂μ) = exp (-b*t^2) * M := by
    unfold V U
    simp_rw [mul_assoc (exp _) (ρ t _)]
    rw [integral_const_mul,hm]
  have hu (t : ℝ) (p : Ω) : 0 ≤ U t p := mul_nonneg (exp_nonneg _) (hn t p)
  have hu' : Measurable (Function.uncurry U) := by
    exact Measurable.mul (by fun_prop : Measurable (fun x : ℝ × Ω => exp (-b*x.1^2))) hρ
  have hiu : Integrable (Function.uncurry U) (volume.prod μ) := by
    apply (integrable_prod_iff hu'.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun t => (hi t).const_mul (exp (-b*t^2)),?_⟩
    simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (hu _ _),hU]
    exact (integrable_exp_neg_mul_sq hb).mul_const _
  have hiv : Integrable (Function.uncurry V) (volume.prod μ) := by
    refine hiu.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (hu'.mul (by fun_prop : Measurable (fun x : ℝ × Ω => cos (l*x.1+φ x.2)))).aestronglyMeasurable
    · obtain ⟨t,x⟩ := p
      simp only [Function.uncurry_apply_pair,V,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hu _ _)]
      exact mul_le_of_le_one_right (hu _ _) (abs_cos_le_one _)
  have ht (p : Ω) : (∫ t, V t p) ≤ exp (-(l^2)/(4*B)) * ∫ t, U t p := by
    unfold V U
    simp_rw [hq,mul_assoc (ρ 0 p)]
    rw [integral_const_mul,integral_const_mul,mul_left_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (gaussian_wave hB (a p) l (φ p)) (hn 0 _)
  have H := integral_mono hiv.integral_prod_right
    (hiu.integral_prod_right.const_mul (exp (-(l^2)/(4*B)))) ht
  simp only [Function.uncurry_apply_pair] at H
  rw [integral_const_mul,← integral_integral_swap hiv,← integral_integral_swap hiu] at H
  simp_rw [hV,hU] at H
  rw [integral_mul_const,integral_mul_const,integral_gaussian] at H
  rw [div_le_iff₀ hZ]
  apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos (div_pos pi_pos hb))
  linarith only [H]

end Orientation
