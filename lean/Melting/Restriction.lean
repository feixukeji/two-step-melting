import Melting.Penalty
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Scalar restriction by Gaussian approximation and finite interval averages.
No Poisson summation or regularity of the Fourier transform is needed. -/
noncomputable section
open MeasureTheory Real Function Filter Orientation.Joint
open scoped Topology
namespace Melting

def CosPositive (f : ℝ → ℝ) := ∀ a : ℝ, 0 ≤ ∫ t, f t * cos (a*t)

lemma at_zero_nonneg {f : ℝ → ℝ} (hi : Integrable f) (hc : Continuous f)
    {K : ℝ} (hb : ∀ t, |f t| ≤ K) (hp : CosPositive f) : 0 ≤ f 0 := by
  let w := fun x : ℝ => exp (-1 * x^2)
  have hw : Integrable w := by
    have h := bell_integrable one_pos 0
    unfold bell at h; simpa [w] using h
  have hZ : 0 < ∫ x, w x := by unfold w; rw [integral_gaussian]; positivity
  have ht : Tendsto (fun a : ℝ => ∫ x, w x * f (x/a)) atTop (𝓝 (∫ x, w x * f 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ (hw.mul_const K)
    · exact Eventually.of_forall fun x => tendsto_const_nhds.mul
        ((hc.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id))
    · exact Eventually.of_forall fun a =>
        hw.aestronglyMeasurable.mul (hc.measurable.comp (measurable_id.div_const a)).aestronglyMeasurable
    · exact Eventually.of_forall fun a => Eventually.of_forall fun x => by
        simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (show 0 < w x from exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hb _) (exp_nonneg _)
  rw [integral_mul_const] at ht
  apply nonneg_of_mul_nonneg_right (ge_of_tendsto ht ?_) hZ
  filter_upwards [Ioi_mem_atTop 0] with a (ha : 0 < a)
  let b := 1/(4*a^2)
  have hb' : 0 < b := by unfold b; positivity
  let Z := ∫ t : ℝ, exp (-b*t^2)
  have hz : 0 < Z := by unfold Z; rw [integral_gaussian]; positivity
  let k := fun t => w (a*t)
  have he (x : ℝ) : (∫ t, bell b 0 t * cos (t * AddMonoidHom.id ℝ x)) = Z * k x := by
    have hh := (bell_wave hb' 0 x 0).2
    rw [show -(x^2)/(4*b) = -1*(a*x)^2 by unfold b; field_simp] at hh
    simpa [Z,k,w] using hh
  have hh := (mixture_integral (bell_integrable hb' 0) (L := AddMonoidHom.id ℝ)
    measurable_id hi he).2
  have hpos : 0 ≤ ∫ t, f t * k t := by
    apply nonneg_of_mul_nonneg_right _ hz
    rw [← hh]
    exact integral_nonneg (fun t => mul_nonneg (exp_nonneg _) (hp t))
  have hd := Measure.integral_comp_div (fun t => f t * k t) a
  simp only [k,mul_div_cancel₀ _ ha.ne',smul_eq_mul] at hd
  simp_rw [mul_comm (w _) (f _)]
  rw [hd]
  exact mul_nonneg (abs_nonneg _) hpos

lemma cosine_translate {f : ℝ → ℝ} (hi : Integrable f) (a z : ℝ) :
    (∫ t, f (z+t) * cos (a*t)) =
      (∫ t, f t * cos (a*t)) * cos (a*z) + (∫ t, f t * sin (a*t)) * sin (a*z) := by
  have h₁ : Integrable fun t => f t * cos (a*t) := by
    apply hi.norm.mono' (hi.aestronglyMeasurable.mul
      (measurable_const.mul measurable_id).cos.aestronglyMeasurable)
    filter_upwards with t
    simp only [Pi.mul_apply,id_eq]
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  have h₂ : Integrable fun t => f t * sin (a*t) := by
    apply hi.norm.mono' (hi.aestronglyMeasurable.mul
      (measurable_const.mul measurable_id).sin.aestronglyMeasurable)
    filter_upwards with t
    simp only [Pi.mul_apply,id_eq]
    rw [norm_mul,Real.norm_eq_abs (sin _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  rw [← integral_mul_const,← integral_mul_const,← integral_add (h₁.mul_const _) (h₂.mul_const _),
    ← integral_add_left_eq_self (fun t => f t * cos (a*t) * cos (a*z) +
        f t * sin (a*t) * sin (a*z)) z]
  apply integral_congr_ae
  filter_upwards with t
  rw [show a*t = a*(z+t) - a*z by ring, cos_sub]
  ring

lemma translates_nonneg {f : ℝ → ℝ} (hi : Integrable f) (hc : Continuous f)
    {K : ℝ} (hb : ∀ t, |f t| ≤ K) (hp : CosPositive f) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f ((i:ℝ)-j) := by
  let D := Finset.range n
  let U := fun (i j : ℕ) (t : ℝ) => f (((i:ℝ)-j)+t)
  let H := fun t => ∑ i ∈ D, ∑ j ∈ D, U i j t
  have hu (i j) : Integrable (U i j) := hi.comp_add_left _
  have hu' (i j) : Continuous (U i j) := hc.comp (continuous_const.add continuous_id)
  have hB (t) : |H t| ≤ ∑ _i ∈ D, ∑ _j ∈ D, K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hb _)
  suffices 0 ≤ H 0 by simpa [H,U,D] using this
  apply at_zero_nonneg (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hu i j) (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => hu' i j) hB
  intro a
  have ht (i j) : Integrable fun t => U i j t * cos (a*t) := by
    apply (hu i j).norm.mono' ((hu i j).aestronglyMeasurable.mul
      (measurable_const.mul measurable_id).cos.aestronglyMeasurable)
    filter_upwards with t
    simp only [Pi.mul_apply,id_eq]
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum D (fun i _ => integrable_finsetSum _ fun j _ => ht i j)]
  simp_rw [integral_finsetSum D (fun j _ => ht _ j)]
  unfold U
  simp_rw [cosine_translate hi, mul_sub a,cos_sub,sin_sub]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_add,mul_sub,← Finset.mul_sum,
    ← Finset.sum_mul,← mul_assoc]
  have hx := hp a
  convert mul_nonneg hx (add_nonneg
    (sq_nonneg (∑ i ∈ D, cos (a*i))) (sq_nonneg (∑ i ∈ D, sin (a*i)))) using 1
  ring

end Melting
