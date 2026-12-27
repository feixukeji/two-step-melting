import Melting.Upper.Blocks

/-! Choice of the shift amplitude, including the loss at the logarithmic
inner cutoff. The additive constant allows every m ≥ 1. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

lemma cutoff_log {m : ℕ} (hm : 1 ≤ (m:ℝ)) :
    log m / 2 - (log 10 + log 4100) ≤ log ((m:ℝ) / 10 / inner m) := by
  have hp : (0:ℝ) < m := by linarith
  have h0 : 0 < 10*log (2+(m:ℝ)) := mul_pos (by norm_num) (log_pos (by linarith))
  have hi : 0 < inner m := mul_pos (by norm_num) (h0.trans_le (Nat.le_ceil _))
  have h1 := one_le_sqrt.mpr hm
  have h2 := log_le_log (by positivity : (0:ℝ) < 2+m)
    (show 2+(m:ℝ) ≤ 3*m by linarith)
  rw [log_mul (by norm_num) hp.ne'] at h2
  have h3 := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le] at h3
  have h4 : inner m ≤ 4100 * √m := by
    unfold inner
    linarith [Nat.ceil_lt_add_one h0.le,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h5 := log_le_log hi h4
  rw [log_mul (by norm_num) (by positivity),log_sqrt hp.le] at h5
  rw [log_div (by positivity) hi.ne',log_div hp.ne' (by norm_num)]
  linarith

private lemma shift_power {a D s : ℝ} {m : ℕ} (ha : 0 < a) (_hd : 0 < D)
    (hs : 0 < s) (hds : D*s ≤ a/4) (hm : 1 ≤ (m:ℝ)) :
    (m:ℝ)^(-(10:ℝ)) + exp (-(a*s)*log ((m:ℝ)/10/inner m) + D*s^2*(1+log m)) ≤
      (1+exp (a*s*(log 10+log 4100) + D*s^2)) * (m:ℝ)^(-min 10 (a*s/4)) := by
  have hp : (0:ℝ) < m := by linarith
  have hl := log_nonneg hm
  rw [add_mul,one_mul]
  apply add_le_add
  · exact Real.rpow_le_rpow_of_exponent_le hm (neg_le_neg (min_le_left _ _))
  rw [rpow_def_of_pos hp,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (cutoff_log hm) (mul_pos ha hs).le,
    mul_le_mul_of_nonneg_right hds (mul_nonneg hs.le hl),
    mul_le_mul_of_nonneg_left (min_le_right (10:ℝ) (a*s/4)) hl]

theorem ShiftBound.decay {L : ℕ} {γ K α : ℝ} (h : ShiftBound L γ K α)
    (hL : 0 < L) (ha : α ≠ 0) :
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      cAng L m γ K α ≤ C * (m:ℝ)^(-t) := by
  obtain ⟨C,D,ε,hC,hD,hε,h⟩ := h
  let a := |α| / L
  have hp : 0 < a := div_pos (abs_pos.mpr ha) (by positivity)
  let s := min ε (a/4/D)
  have hs : 0 < s := lt_min hε (by positivity)
  have hd : D*s ≤ a/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (min_le_right _ _)
  obtain ⟨m₀,hm⟩ := h s hs (min_le_left _ _)
  refine ⟨C*(1+exp (a*s*(log 10+log 4100) + D*s^2)),min 10 (a*s/4),
    by positivity,by positivity,max 1 m₀,?_⟩
  intro m h'
  obtain ⟨h1,h2⟩ := max_le_iff.mp h'
  have hb := hm m h2
  rw [show |α| * s / (L:ℝ) = a*s by unfold a; ring] at hb
  apply hb.trans
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (shift_power hp hD hs hd (by exact_mod_cast h1)) hC.le

end Melting.Upper
