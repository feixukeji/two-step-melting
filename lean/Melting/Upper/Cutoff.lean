import Melting.Upper.LocalLog

noncomputable section
open Orientation Finset Real
namespace Melting.Upper.Twist

variable {m n : ℕ} {κ K C t : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K)

lemma volume_budget (m : ℕ) : (∑ i : Obj m, budget i) ≤ ((2:ℝ)*(m+1)+1)^2 := by
  simpa [card_square] using sum_budget m (fun _ => 1) (fun _ => by norm_num)

lemma budget_cut (hm : Large m) :
    (∑ i : Obj m, budget i) * exp (-(layers m:ℝ)) ≤ (m:ℝ)^(-(10:ℝ))/2 := by
  have hp : (0:ℝ) < m := by linarith [hm.1]
  have hs : (∑ i : Obj m, budget i) ≤ (5*(m:ℝ))^2 :=
    (volume_budget m).trans (pow_le_pow_left₀ (by positivity) (by linarith [hm.1]) 2)
  have hl : 20*log m ≤ layers m := le_trans (mul_le_mul_of_nonneg_left
    (log_le_log hp (by linarith : (m:ℝ) ≤ 2+m)) (by norm_num)) (Nat.le_ceil _)
  apply (mul_le_mul hs (exp_monotone (neg_le_neg hl)) (exp_nonneg _) (sq_nonneg _)).trans
  rw [show (20:ℝ)*log m = log ((m:ℝ)^20) by rw [log_pow]; norm_num,
    exp_neg,exp_log (by positivity),rpow_neg hp.le,show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]
  have hh : (50:ℝ) ≤ (m:ℝ)^8 := by
    have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ m by linarith [hm.1]) (show 1 ≤ 8 by decide)
    linarith [hm.1]
  field_simp
  linarith

lemma cutoff_one (hm : Large m) : (m:ℝ)^(-(10:ℝ))/2 ≤ 1 := by
  have hh : 1 ≤ (m:ℝ) := by linarith [hm.1]
  linarith [Real.rpow_le_one_of_one_le_of_nonpos hh (by norm_num : -(10:ℝ) ≤ 0)]

lemma residual_error (H : Parameters K t C n) (hm : Large m) (X : Field m) :
    ‖(Z hk hu n t X:ℂ) - Complex.exp (initialLog hk hu n t (layers m) X)‖ ≤
      (m:ℝ)^(-(10:ℝ)) * Z hk hu n t X := by
  have he := (log_err hk hu H (layers m) X).trans (budget_cut hm)
  let s := initialLog hk hu n t (layers m) X
  let a := Z hk hu n t X
  have hp : 0 < a := Z_pos hk hu H X
  have ht : ‖Complex.exp (s - (log a:ℂ)) - 1‖ ≤ (m:ℝ)^(-(10:ℝ)) :=
    (Complex.norm_exp_sub_one_le (he.trans (cutoff_one hm))).trans (by linarith only [he])
  rw [Complex.exp_sub,← Complex.ofReal_exp,exp_log hp,div_sub_one (by exact_mod_cast hp.ne'),
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp,norm_sub_rev] at ht
  exact ht

lemma initial_bound (H : Parameters K t C n) (hm : Large m) (X : Field m) :
    (initialLog hk hu n t (layers m) X).re ≤ log (Z hk hu n t X)+1 := by
  have h := (Complex.re_le_norm _).trans (((log_err hk hu H (layers m) X).trans
    (budget_cut hm)).trans (cutoff_one hm))
  rw [Complex.sub_re,Complex.ofReal_re] at h
  linarith

end Melting.Upper.Twist
