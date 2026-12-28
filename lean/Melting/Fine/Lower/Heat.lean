import Melting.Fine.Lower.Symbol
import Orientation.Joint.Gaussian

/-! Integrating over heat times retains the cancellation between the two
insertions: at every positive time the Gaussian cosine integral is nonnegative. -/
noncomputable section
open Orientation Orientation.Infinite Orientation.Joint Real MeasureTheory
namespace Melting.Fine.Lower

def heat (t : ℝ) (k : V) := exp (-t * Q k)
variable {t : ℝ}

lemma heat_int (ht : 0 < t) : Integrable (heat t) := by
  have h := integrable_exp_neg_mul_sq (half_pos ht)
  have hs : Integrable (fun k : V => exp (-(t/2) * k.1^2) * exp (-(t/2)*k.2^2)) :=
    h.mul_prod h
  refine hs.mono' (by unfold heat Q; fun_prop) ?_
  filter_upwards with k
  rw [heat,Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (Q_lower k) ht.le]

lemma heat_cos_int (ht : 0 < t) (u v : ℝ) :
    Integrable (fun k : V => heat t k * cos (k.1*u+k.2*v)) := by
  apply (heat_int ht).norm.mono' (by unfold heat Q; fun_prop)
  filter_upwards with k
  rw [norm_mul,Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

lemma heat_cos (ht : 0 < t) (u v : ℝ) :
    (∫ k : V, heat t k * cos (k.1*u+k.2*v)) =
      π / area * t⁻¹ * exp (-(v^2)/(4*t)) *
        exp (-((u+v/2)^2)/(4*(t*area^2))) := by
  have ha := area_pos
  have hb : 0 < t * area^2 := by positivity
  have he (p q : ℝ) : heat t (p,q) = bell (t*area^2) 0 p * bell t (p/2) q := by
    rw [heat,bell,bell,← exp_add,area_sq]
    congr 1; simp only [Q]; ring
  have hi (p : ℝ) :
      (∫ q : ℝ, heat t (p,q) * cos (p*u+q*v)) =
        (∫ q : ℝ, exp (-t*q^2)) * exp (-(v^2)/(4*t)) *
          (bell (t*area^2) 0 p * cos (0 + p*(u+v/2))) := by
    simp_rw [he,mul_assoc]
    rw [integral_const_mul,(bell_wave ht _ _ _).2]
    rw [show p*u+p/2*v = 0+p*(u+v/2) by ring]; ring
  rw [show (volume : Measure V) = volume.prod volume from rfl,
    integral_prod _ (heat_cos_int ht u v)]
  simp_rw [hi]
  rw [integral_const_mul,(bell_wave hb _ _ _).2,zero_mul,zero_add,cos_zero,mul_one,
    integral_gaussian,integral_gaussian]
  have hm : √(π/t) * √(π/(t*area^2)) = π / area * t⁻¹ := by
    rw [← sqrt_mul (by positivity),show π/t * (π/(t*area^2)) = (π / area * t⁻¹)^2 by
      field_simp,Real.sqrt_sq (by positivity)]
  rw [← hm]; ring

lemma heat_mass (ht : 0 < t) : (∫ k, heat t k) = π / area * t⁻¹ := by
  simpa using heat_cos ht 0 0

def pairHeat (x y : T) (t : ℝ) (k : V) := heat t k * osc x y k

lemma pairHeat_int (ht : 0 < t) (x y : T) : Integrable (pairHeat x y t) := by
  have he : pairHeat x y t = fun k => 2 * heat t k - 2 * (heat t k * cos (arg x y k)) := by
    funext k; rw [pairHeat,osc_eq]; ring
  rw [he]
  exact ((heat_int ht).const_mul _).sub ((heat_cos_int ht _ _).const_mul _)

lemma pairHeat_bound (ht : 0 < t) (x y : T) :
    (∫ k in bz, pairHeat x y t k) ≤ (2 * π / area) * t⁻¹ := by
  have ha := area_pos
  apply (setIntegral_le_integral (pairHeat_int ht x y)
    (.of_forall fun k => mul_nonneg (exp_nonneg _) (sq_nonneg _))).trans
  have he (k) : pairHeat x y t k =
      2 * heat t k - 2 * (heat t k * cos (k.1*((x.1:ℝ)-y.1) + k.2*((x.2:ℝ)-y.2))) := by
    rw [pairHeat,osc_eq,arg]; ring
  simp_rw [he]
  rw [integral_sub ((heat_int ht).const_mul _) ((heat_cos_int ht _ _).const_mul _),
    integral_const_mul,integral_const_mul,heat_mass ht,heat_cos ht]
  exact (sub_le_self _ (by positivity)).trans_eq (by ring)

def band (x y : T) (s : ℝ) (k : V) := ∫ t in Set.Ioc 1 s, pairHeat x y t k

lemma joint_int (x y : T) (s : ℝ) :
    Integrable (Function.uncurry (pairHeat x y))
      ((volume.restrict (Set.Ioc 1 s)).prod (volume.restrict bz)) := by
  have hc : Continuous (Function.uncurry (pairHeat x y)) := by
    change Continuous (fun p : ℝ × V => pairHeat x y p.1 p.2)
    simp only [pairHeat,heat,osc_eq,arg,Q]
    fun_prop
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self
        (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))

lemma band_int (x y : T) (s : ℝ) : IntegrableOn (band x y s) bz :=
  (joint_int x y s).integral_prod_right

lemma band_bound (x y : T) {s : ℝ} (hs : 1 ≤ s) :
    (∫ k in bz, band x y s k) ≤ 2*π/area * log s := by
  have ht : 0 < s := by linarith
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 s) := by
    apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
    exact (continuousOn_id.inv₀ (fun t h => ne_of_gt (zero_lt_one.trans_le h.1))).integrableOn_compact
      isCompact_Icc
  unfold band
  rw [← integral_integral_swap (joint_int x y s)]
  apply le_trans (b := ∫ t in Set.Ioc 1 s, (2*π/area)*t⁻¹)
  · apply integral_mono_ae (joint_int x y s).integral_prod_left (hi.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact pairHeat_bound (zero_lt_one.trans h.1) x y
  rw [integral_const_mul,← intervalIntegral.integral_of_le hs,integral_inv_of_pos one_pos ht,div_one]

lemma band_eq (x y : T) {s : ℝ} (hs : 1 ≤ s) {k : V} (hk : 0 < Q k) :
    band x y s k = (heat 1 k - heat s k) / Q k * osc x y k := by
  simp only [band,pairHeat,heat,show ∀ t : ℝ, -t * Q k = -Q k * t by intro t; ring]
  rw [integral_mul_const,← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hk.ne'),
    integral_exp,smul_eq_mul]
  ring

end Melting.Fine.Lower
