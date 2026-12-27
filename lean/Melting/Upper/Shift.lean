import Melting.Upper.Approximate

/-! The angular shift. Combine the exact analytic scalar factor and the
local logarithmic approximation, then use the original denominator. -/
noncomputable section
open Orientation Real MeasureTheory Finset Filter
namespace Melting.Upper.Twist
open Gaussian

variable {m n : ℕ} {κ K t C r : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K) (H : Parameters K t C n)

def totalCost (K t : ℝ) := 17280*scalarCost K t + logCost K t
def charge (K t r : ℝ) (m : ℕ) := 1 + totalCost K t * r^2 * (1+log m)

lemma total_pos (K : ℝ) {t : ℝ} (ht : 0 < t) : 0 < totalCost K t := by
  have := logCost_pos K ht
  have h := scalarCost_pos K ht
  unfold totalCost; positivity

lemma V_cost (hm : Large m) (hr : |r| ≤ 1/512)
    (h : Admissible (shift m r) (gauge m r)) (Y : Field m) :
    ‖V hk hu H (shift m r) (gauge m r) h Complex.I Y‖ ≤
      exp (charge K t r m) * Wreal κ t n Y := by
  let T := (trajectory_exists H hk hu Y h.half).some
  let p := basePoint hk hu H Y
  have hs : ‖scalar hk hu t n (T.q Complex.I)‖ ≤
      ‖scalar hk hu t n (liftArray p.u)‖ * exp (scalarCost K t * (17280*r^2*(1+log m))) :=
    (T.scalar_cost H h.half).trans (mul_le_mul_of_nonneg_left (exp_monotone
      (mul_le_mul_of_nonneg_left (drive_l2 hm r) (scalarCost_pos _ H.ht).le)) (norm_nonneg _))
  change ‖scalar hk hu t n (T.q Complex.I) * Complex.exp (T.Vlog H (gauge m r) Complex.I)‖ ≤ _
  rw [norm_mul,Complex.norm_exp,(p.factor H).1]
  apply (mul_le_mul hs (exp_monotone (T.Vlog_cost H hm hr)) (exp_nonneg _)
    (by positivity)).trans
  have he : scalarCost K t * (17280*r^2*(1+log m)) +
      (log (Z hk hu n t p.X) + 1 + logCost K t*r^2*(1+log m)) =
      charge K t r m + log (Z hk hu n t p.X) := by unfold charge totalCost; ring
  rw [mul_assoc,← exp_add,he,exp_add,exp_log (Z_pos hk hu H _)]
  exact le_of_eq (by ring)

include hk hu in
theorem approximate (hm : Large m) (hr : |r| ≤ 1/512) :
    Approximation κ t n (shift m r) ((m:ℝ)^(-(10:ℝ))) (charge K t r m)
      (V hk hu H (shift m r) (gauge m r) (shift_admissible hm hr)) := by
  have h := shift_admissible hm hr
  refine ⟨V_meas hk hu H h,V_holo hk hu H h,⟨cap m K t,(cap_pos m _ H.ht).le,
    fun z hz Y => V_bound hk hu H h Y hz⟩,?_,?_,V_cost hk hu H hm hr h⟩
  · intro a ha Y
    rw [V_real hk hu H h Y _ ha,V_zero hk hu H h]
  · intro Y
    rw [V_zero hk hu H h]
    exact trace_error hk hu H hm Y

lemma sign_choice {α s : ℝ} (ha : α ≠ 0) (hs : 0 < s) :
    ∃ r : ℝ, |r| = s ∧ α*r = |α| *s := by
  rcases lt_or_gt_of_ne ha with h|h
  · exact ⟨-s,by rw [abs_neg,abs_of_pos hs],by rw [abs_of_neg h]; ring⟩
  · exact ⟨s,abs_of_pos hs,by rw [abs_of_pos h]⟩

include hk hu H in
theorem shift_exists {L : ℕ} (hL : 0 < L) {α : ℝ} (ha : α ≠ 0) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1/512) (hm : Large m)
    (hbig : 1 ≤ s^2*(1+log m)) :
    ∃ (U : Field m) (V : ℂ → Field m → ℂ) (b : ℝ),
      Approximation κ t n U ((m:ℝ)^(-(10:ℝ))) b V ∧
      prior t U + b ≤ (1728*gamma t+1+totalCost K t)*s^2*(1+log m) ∧
      shiftGain L m α s ≤ source (hex m) (α/L) U := by
  obtain ⟨r,hr,hr'⟩ := sign_choice ha hs
  refine ⟨shift m r,_,charge K t r m,approximate hk hu H hm (hr.le.trans hs'),?_,
    uniform_gain hm hL ha hs hr'⟩
  have he : r^2 = s^2 := by rw [← sq_abs,hr]
  have hh := shift_prior hm H.ht r
  unfold charge
  rw [he] at hh ⊢
  linarith only [hh,hbig]

end Melting.Upper.Twist

namespace Melting
open Upper

theorem angular_truncation : Truncation := by
  intro K₀ t C _ L hL H K hk hu α ha
  have hg := Gaussian.gamma_pos H.ht
  have ht := Twist.total_pos (1+K₀) H.ht
  refine ⟨1728*Gaussian.gamma t + 1 + Twist.totalCost (1+K₀) t,1/512,
    by positivity,by norm_num,?_⟩
  intro s hs hs'
  obtain ⟨N,hN⟩ := eventually_large
  obtain ⟨M,hM⟩ := exists_nat_gt (exp (1/s^2))
  refine ⟨max M N,?_⟩
  intro m hm
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  have he : exp (1/s^2) < m := hM.trans_le (by exact_mod_cast hm₁)
  have hl := log_lt_log (exp_pos _) he
  rw [log_exp] at hl
  have hbig : 1 ≤ s^2*(1+log m) := by
    rw [mul_comm,← div_le_iff₀ (by positivity : 0 < s^2)]
    linarith
  exact Twist.shift_exists (by linarith : 1 ≤ 1+K) (by linarith : 1+K ≤ 1+K₀)
    H hL ha hs hs' (hN m hm₂) hbig

theorem u : U := u_of_shift angular_truncation

end Melting
