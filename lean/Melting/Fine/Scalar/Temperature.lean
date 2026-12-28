import Melting.Fine.Scalar.Budget

noncomputable section
open Orientation Real Filter
open scoped Topology
namespace Melting.Fine.Scalar.Gas

lemma radius_scale {w β : ℝ} (hw : 0 < w) (hb : 0 < β) (hu : β ≤ 1) :
    minRadius w β ≤ minRadius w 1 / β^3 := by
  have ht : β ≤ √β := le_sqrt_of_sq_le (by nlinarith)
  have hs : factor w β * β ≤ factor w 1 := by
    have he : √(2*β*w) = √β*√(2*w) := by rw [← sqrt_mul hb.le]; congr 1; ring
    rw [factor,factor,costScale,costScale,he,sqrt_one,inv_one,mul_one,mul_inv_rev]
    have hi : (√β)⁻¹*β ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity),mul_one]; exact ht
    linarith only [hi,hu,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (√(2*w))⁻¹)]
  have hf := zero_le_one.trans (factor_le w β)
  have hh := pow_le_pow_left₀ (by positivity) hs 3
  rw [le_div_iff₀ (by positivity)]
  unfold minRadius
  linarith only [hh]

theorem warm_exists {w : ℝ} (hw : 0 < w) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, 0 < β → β ≤ b → ∃ r L, Warm w β r L := by
  let a := (1+24*w)/π
  let c := π/(2*a)
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  let D := exp 1*Hot.totalTaxi*minRadius w 1/c^3
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul D
  rw [mul_zero] at ht
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually_lt_const
    (show (0:ℝ) < small by unfold small; norm_num))
  refine ⟨min 1 (min (1/(4*a)) (c/(|M|+1))),by positivity,fun β hb hu => ?_⟩
  obtain ⟨h₁,hu⟩ := le_min_iff.mp hu
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp hu
  rw [le_div_iff₀ (by positivity)] at h₂ h₃
  have h₄ : M ≤ c/β := by
    rw [le_div_iff₀ hb]
    linarith only [hb,h₃,mul_le_mul_of_nonneg_right (le_abs_self M) hb.le]
  have hr : 0 < a*β := by positivity
  have hs : 2*(a*β) ≤ π := by linarith [pi_gt_three]
  have he : Strain.rate w β = π*(a*β) := by unfold Strain.rate a; field_simp
  refine ⟨a*β,minRadius w β,⟨hw,hb,hr,by linarith,he.le⟩,
    ⟨hr,hs,by linarith,?_,?_⟩,le_rfl⟩
  · unfold minRadius
    linarith only [one_le_pow₀ (factor_le w β) (n := 3)]
  · apply (mul_le_mul_of_nonneg_left (radius_scale hw hb h₁) (Strain.price_pos _).le).trans
    apply le_trans _ (hM _ h₄).le
    rw [Strain.price,sub_eq_add_neg,exp_add,show π/(2*(a*β)) = c/β by unfold c; field_simp]
    unfold D
    exact le_of_eq (by field_simp)

end Melting.Fine.Scalar.Gas
