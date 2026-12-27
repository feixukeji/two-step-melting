import Orientation.Order

/-! From characteristic functions to moments using the already established
fourth moment. There is no exchange of a derivative with a lattice sum. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Orientation

private lemma sin_lower_sq (x : ℝ) : x^2 - x^4/3 ≤ sin x ^ 2 := by
  have hh (y : ℝ) (h : 0 ≤ y) : y^2 - y^4/3 ≤ sin y ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left (sin_ge_sub_cube h) h, sq_nonneg (y - sin y)]
  rcases le_total 0 x with h | h
  · exact hh x h
  · simpa [sin_neg,show (-x)^4 = x^4 by ring] using hh (-x) (neg_nonneg.mpr h)

lemma cos_upper (x : ℝ) : cos x ≤ 1 - x^2/2 + x^4/24 := by
  have h := sin_lower_sq (x/2)
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h
  linarith

variable {w₀ β : ℝ} {w : Core} {Λ : Region} {g : State → ℝ}

lemma gibbs_cosine_upper (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hg : Controlled Λ g) (t : ℝ) :
    gibbs Λ w β (fun s => cos (t * g s)) ≤
      1 - t^2/2 * gibbs Λ w β (fun s => g s ^ 2) +
        t^4/24 * gibbs Λ w β (fun s => g s ^ 4) := by
  have hm := mass_pos Λ 0 0 0 hw hb (vacuum_allowed hw)
  have h₀ := integrable_density Λ 0 0 0 hw hb
  have h₂ := (hg.moment hw hb 0 0 2).const_mul (t^2/2)
  have h₄ := (hg.moment hw hb 0 0 4).const_mul (t^4/24)
  have h := integral_mono (hg.cosine hw hb t) ((h₀.sub h₂).add h₄) (by
    intro p
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith only [mul_le_mul_of_nonneg_left (cos_upper (t * g (fill Λ 0 p)))
      (density_nonneg Λ 0 0 0 w β p)])
  simp only [Pi.add_apply,Pi.sub_apply] at h
  erw [integral_add (h₀.sub h₂) h₄, integral_sub h₀ h₂,integral_const_mul,integral_const_mul] at h
  unfold gibbs resample
  rw [← mul_div_assoc,← mul_div_assoc,← div_self hm.ne',← sub_div,← add_div]
  exact div_le_div_of_nonneg_right h hm.le

theorem variance_of_cosine (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hg : Controlled Λ g) (M : ℝ)
    (h : ∀ t : ℝ, exp (-M * t^2) ≤ gibbs Λ w β (fun s => cos (t * g s))) :
    gibbs Λ w β (fun s => g s ^ 2) ≤ 2 * M := by
  let m := gibbs Λ w β (fun s => g s ^ 4)
  let f := fun t : ℝ => 2 * M + t^2 * m / 12
  have ht : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 (2 * M)) := by
    have hc : Continuous f := by unfold f; fun_prop
    have hh : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 (f 0)) := hc.continuousAt.continuousWithinAt
    simpa [f] using hh
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hn : t ≠ 0 := ht'
  have hu := ((add_one_le_exp _).trans (h t)).trans (gibbs_cosine_upper hw hb hg t)
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hn)
  unfold f m
  linarith only [hu]

end Orientation
