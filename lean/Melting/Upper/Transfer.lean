import Melting.Upper.Blocks

noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Upper

lemma gibbs_bounded {w β : ℝ} (hw : 0 < w) (hb : 0 < β) (Λ : Region)
    (F : State → ℝ) (h : ∀ s, |F s| ≤ 1) : gibbs Λ (quadratic w) β F ≤ 1 := by
  have hq := admissible_quadratic hw
  have hm := mass_pos Λ 0 0 0 hq hb (vacuum_allowed hq)
  rw [gibbs,resample,div_le_iff₀ hm,one_mul]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrable_density Λ 0 0 0 hq hb)
  apply Filter.Eventually.of_forall
  intro i
  have hd := Orientation.density_nonneg Λ 0 0 0 (quadratic w) β i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hd]
  exact mul_le_of_le_one_right hd (h _)

variable {δ : ℝ} {L : ℕ} {F : Corr} {C t : ℝ} {m₀ : ℕ}

def blockScale (L : ℕ) (δ : ℝ) := 3*L/δ
lemma blockScale_pos (hL : 0 < L) (hd : 0 < δ) : 0 < blockScale L δ := by unfold blockScale; positivity

lemma side_radius (hL : 0 < L) (hd : 0 < δ) (r : ℝ) :
    r ≤ blockScale L δ * (side L δ r + 1 : ℝ) := by
  have h := le_of_lt (Nat.lt_floor_add_one (δ*r/(3*L)))
  change δ*r/(3*L) ≤ (side L δ r:ℝ)+1 at h
  rw [div_le_iff₀ (by positivity)] at h
  unfold blockScale
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith

lemma transfer_exp (hL : 0 < L) (hd : 0 < δ) (hb : ∀ Λ x y, F Λ x y ≤ 1)
    (hC : 0 < C) (ht : 0 < t)
    (h : ∀ Λ x y, Bulk δ Λ x y → ∀ m, m = side L δ (radius x y) → m₀ ≤ m →
      F Λ x y ≤ C * exp (-t*(m:ℝ))) : ExpUpper (Bulk δ) F := by
  let B := blockScale L δ
  have hB : 0 < B := blockScale_pos hL hd
  refine ⟨max (exp (t*(m₀+1))) (C*exp t),t/B,by positivity,by positivity,?_⟩
  intro Λ x y hxy
  let r := radius x y
  let m := side L δ r
  have hr : t/B*r ≤ t*((m:ℝ)+1) := by
    have hr' : r ≤ B*((m:ℝ)+1) := side_radius hL hd r
    rw [div_mul_eq_mul_div,div_le_iff₀ hB]
    linarith only [mul_le_mul_of_nonneg_left hr' ht.le]
  by_cases hm : m₀ ≤ m
  · apply (h Λ x y hxy m rfl hm).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_nonneg _))
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [exp_le_exp,neg_mul,neg_mul]
    linarith
  · apply (hb Λ x y).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_nonneg _))
    rw [← exp_add,one_le_exp_iff,neg_mul]
    have hm' : (m:ℝ) ≤ m₀ := by exact_mod_cast le_of_not_ge hm
    linarith only [hr,mul_le_mul_of_nonneg_left hm' ht.le]

lemma transfer_pow (hL : 0 < L) (hd : 0 < δ) (hb : ∀ Λ x y, F Λ x y ≤ 1)
    (hC : 0 < C) (ht : 0 < t) (hm₀ : 1 ≤ m₀)
    (h : ∀ Λ x y, Bulk δ Λ x y → ∀ m, m = side L δ (radius x y) → m₀ ≤ m →
      F Λ x y ≤ C * (m:ℝ)^(-t)) : PowUpper (Bulk δ) F := by
  let B := blockScale L δ
  have hB : 0 < B := blockScale_pos hL hd
  refine ⟨max ((2+B*(m₀+1))^t) (C*(2+2*B)^t),t,by positivity,ht,?_⟩
  intro Λ x y hxy
  let r := radius x y
  let m := side L δ r
  have hr : r ≤ B*((m:ℝ)+1) := side_radius hL hd r
  have hr1 : 1 ≤ r := hxy.2.1
  have hp : 0 < 2+r := by linarith
  change F Λ x y ≤ _ * (2+r)^(-t)
  by_cases hm : m₀ ≤ m
  · have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm₀.trans hm
    have hmp : (0:ℝ) < m := by linarith
    have hlog := log_le_log hp (show 2+r ≤ (2+2*B)*m by nlinarith)
    rw [log_mul (by positivity) hmp.ne'] at hlog
    apply (h Λ x y hxy m rfl hm).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [rpow_def_of_pos hmp,rpow_def_of_pos (by positivity : 0 < 2+2*B),
      rpow_def_of_pos hp,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hlog ht.le]
  · apply (hb Λ x y).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hm' : (m:ℝ) ≤ m₀ := by exact_mod_cast le_of_not_ge hm
    rw [rpow_def_of_pos (by positivity : (0:ℝ) < 2+B*(m₀+1)),rpow_def_of_pos hp,
      ← exp_add,one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_right
      (log_le_log hp (show 2+r ≤ 2+B*(m₀+1) by nlinarith)) ht.le]

end Melting.Upper
