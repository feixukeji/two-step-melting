import Melting.Covariance
import Orientation.Joint.Gaussian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Increasing the action by a square, and projecting an integer row onto
zero, are positive mixtures of the cosine covariance. -/
noncomputable section
open MeasureTheory Real Function Orientation.Joint
namespace Melting
set_option linter.unusedSectionVars false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] {Γ : AddSubgroup G}
  {q : G → ℝ} {F L : G →+ ℝ}

def Improves (μ : Measure G) (F : G →+ ℝ) (w v : G → ℝ) :=
  (∫ x, w x * wave F x ∂μ) * (∫ x, v x ∂μ) ≤
  (∫ x, w x ∂μ) * ∫ x, v x * wave F x ∂μ

lemma mixture_integral {ν : Measure ℝ} [SFinite ν] {b : ℝ → ℝ} (hb : Integrable b ν)
    (hl : Measurable L) {w : G → ℝ} (hw : Integrable w μ)
    {k : G → ℝ} {C : ℝ}
    (hk : ∀ x, (∫ t, b t * cos (t * L x) ∂ν) = C * k x) :
    Integrable (fun t => b t * ∫ x, w x * cos (t * L x) ∂μ) ν ∧
    (∫ t, b t * (∫ x, w x * cos (t * L x) ∂μ) ∂ν) =
      C * ∫ x, w x * k x ∂μ := by
  let D := fun t x => b t * (w x * cos (t * L x))
  have hi : Integrable (uncurry D) (ν.prod μ) := by
    have hm := ((hb.mul_prod hw).aestronglyMeasurable.mul
      (measurable_fst.mul (hl.comp measurable_snd)).cos.aestronglyMeasurable)
    have he : uncurry D = fun p : ℝ × G => b p.1 * w p.2 * cos (p.1 * L p.2) := by
      funext p; simp [D,uncurry,mul_assoc]
    rw [he]
    refine (hb.mul_prod hw).norm.mono' hm (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  constructor
  · simpa only [uncurry,D,integral_const_mul] using hi.integral_prod_left
  · simp_rw [← integral_const_mul]
    rw [integral_integral_swap hi]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only [D]
      simp_rw [mul_left_comm (b _) (w x),integral_const_mul,hk]
      ring

theorem cosine_mixture (h : CellLaw μ Γ) (hq : QuadraticLaw μ Γ q)
    (hf : Character Γ F) (hl : Measurable L) (hz : ∀ m ∈ Γ, L m = 0)
    {ν : Measure ℝ} [SFinite ν] {b : ℝ → ℝ} (hb : Integrable b ν) (hn : ∀ t, 0 ≤ b t)
    {C : ℝ} (hc : 0 < C) (k : G → ℝ)
    (hk : ∀ x, (∫ t, b t * cos (t * L x) ∂ν) = C * k x) :
    Improves μ F (gauss q) (fun x => gauss q x * k x) := by
  obtain ⟨hi,he⟩ := mixture_integral hb hl hq.integrable hk
  obtain ⟨hi',he'⟩ := mixture_integral hb hl (hf.int_mul hq.integrable) hk
  have hh := integral_mono (hi.const_mul (∫ x, gauss q x * wave F x ∂μ))
    (hi'.const_mul (∫ x, gauss q x ∂μ)) (fun t => by
      have ht : Character Γ (t • L) := by
        refine ⟨measurable_const.mul hl,?_⟩
        intro m hm; exact ⟨0,by simp [hz m hm]⟩
      dsimp only
      rw [mul_left_comm _ (b t), mul_left_comm (∫ x, gauss q x ∂μ) (b t)]
      have ht' := covariance_cos h hq hf ht
      simp only [wave,AddMonoidHom.smul_apply,smul_eq_mul] at ht'
      exact mul_le_mul_of_nonneg_left ht' (hn t))
  rw [integral_const_mul,integral_const_mul,he,he'] at hh
  unfold Improves
  simp_rw [mul_right_comm (gauss q _) (k _) (wave F _)]
  apply le_of_mul_le_mul_left _ hc
  linarith only [hh]

theorem add_square (h : CellLaw μ Γ) (hq : QuadraticLaw μ Γ q)
    (hf : Character Γ F) (hl : Measurable L) (hz : ∀ m ∈ Γ, L m = 0)
    {a : ℝ} (ha : 0 < a) :
    Improves μ F (gauss q) (gauss fun x => q x + a * (L x)^2) := by
  let b := 1/(4*a)
  have hb : 0 < b := by unfold b; positivity
  have he : (gauss fun x => q x + a * (L x)^2) =
      fun x => gauss q x * exp (-a * (L x)^2) := by
    funext x; simp [gauss,exp_add,mul_comm]
  rw [he]
  apply cosine_mixture h hq hf hl hz (bell_integrable hb 0) (fun t => (exp_pos _).le)
    (C := ∫ t : ℝ, exp (-b*t^2)) (by rw [integral_gaussian]; positivity)
  intro x
  have hh := (bell_wave hb 0 (L x) 0).2
  rw [show -(L x ^ 2) / (4*b) = -a * L x ^ 2 by unfold b; field_simp] at hh
  simpa using hh

theorem pin_integer (h : CellLaw μ Γ) (hq : QuadraticLaw μ Γ q)
    (hf : Character Γ F) (hl : Measurable L) (hz : ∀ m ∈ Γ, L m = 0)
    (hi : ∀ x, ∃ n : ℤ, L x = n) :
    Improves μ F (gauss q) (fun x => gauss q x * if L x = 0 then 1 else 0) := by
  let ν := volume.restrict (Set.Ioc (0:ℝ) (2*π))
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  refine cosine_mixture h hq hf hl hz (integrable_const (μ := ν) (1:ℝ))
    (fun t => zero_le_one) (C := 2*π) (by positivity) _ ?_
  intro x
  simp only [one_mul,ν]
  rw [← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]
  by_cases hx : L x = 0
  · simp [hx]
  rw [ite_eq_right hx,mul_zero]
  apply (mul_eq_zero.mp _).resolve_left hx
  rw [intervalIntegral.mul_integral_comp_mul_right,integral_cos,zero_mul,sin_zero,sub_zero]
  obtain ⟨n,hn⟩ := hi x
  rw [hn,show 2*π*n = ((2*n : ℤ) : ℝ)*π by push_cast; ring,sin_int_mul_pi]

end Melting
