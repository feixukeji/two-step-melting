import Melting.Upper.Trajectory

noncomputable section
open Orientation Real Metric
open scoped Classical
namespace Melting.Upper.Twist
set_option maxHeartbeats 700000
open Gaussian

variable {m n : ℕ} {κ K t C : ℝ} {hk : 1 ≤ κ} {hu : κ ≤ K}
  (H : Parameters K t C n) {Y U : Field m}

def moveCost (K t : ℝ) := 24*t^2*(16*tiltCost K^2) + 48*t*tiltSecond K
lemma moveCost_pos (K : ℝ) (ht : 0 < t) : 0 < moveCost K t := by
  have := tiltSecond_pos K
  unfold moveCost; positivity

def volumeCost (m : ℕ) : ℝ := ∑ i : Obj m, budget i
lemma volumeCost_nonneg (m : ℕ) : 0 ≤ volumeCost m := Finset.sum_nonneg fun _ _ => budget_pos _

include H in
lemma scalar_bound (p : Base hk hu t n Y) :
    ‖scalar hk hu t n (liftArray p.u)‖ ≤ exp (volumeCost m) * peak t ^ (edges (hex m)).card := by
  have he := (p.factor H).1
  have hp := Z_pos hk hu H p.X
  have hh := (Tree.Polymer.deletion (valid_real hk hu H p.X) site_nonempty
    Finset.univ (small _)).2 ∅ (Finset.empty_subset _)
  rw [Tree.Polymer.Z_empty,log_one,sub_zero,Finset.sdiff_empty] at hh
  have h1 : -volumeCost m ≤ log (Z hk hu n t p.X) := (abs_le.mp hh).1
  have h2 := exp_monotone h1
  rw [exp_neg,exp_log hp] at h2
  have hw := Wreal_bound hk H.ht n Y
  rw [he] at hw
  rw [mul_comm,← div_le_iff₀ (exp_pos _),div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans hw

namespace Trajectory
variable (T : Trajectory hk hu n t Y U)

def correction (T : Trajectory hk hu n t Y U) (H : Parameters K t C n) (z : ℂ) :=
  (t:ℂ) • adjoint (MatrixAt m) (change hk hu n (basePoint hk hu H Y).u (T.q z))

lemma displacement (z : ℂ) :
    T.X z = liftArray (basePoint hk hu H Y).X + z • raw U - T.correction H z := by
  rw [X,correction,change,map_sub,smul_sub,(basePoint hk hu H Y).shift,
    translated,translated,axisLine]
  abel

lemma correction_small {z : ℂ} (hz : z ∈ disk) :
    ‖T.correction H z‖ ≤ ‖drive U‖ := by
  let p := basePoint hk hu H Y
  let dh := change hk hu n p.u (T.q z)
  have hh : ‖T.q z - liftArray p.u‖ ≤ 4*‖drive U‖ := by
    have he := center_diff H (T.eqn z hz) p.center (T.tube z hz) (tube_real _ _ _)
    rw [axisLine,add_sub_cancel_right,map_smul,norm_smul] at he
    change _ ≤ 2*(‖z‖*‖drive U‖) at he
    have hz' : ‖z‖ ≤ 2 := by simpa using (mem_ball.mp hz).le
    linarith only [he,mul_le_mul_of_nonneg_right hz' (norm_nonneg (drive U))]
  have hd : ‖dh‖ ≤ slope K n * (4*‖drive U‖) := by
    have hs := slope_nonneg K n
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have he := tilt_lipschitz hk hu (T.tube z hz i) (tube_real p.u n K i)
    rw [avg_dist,← mul_div_assoc,← div_mul_eq_mul_div] at he
    exact he.trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans hh) hs)
  have ha : ‖adjoint (MatrixAt m) dh‖ ≤ 4*‖dh‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    apply (sharp_bound _).trans
    have h := (norm_le_pi_norm _ i).trans
      (inc_bound (fun j f => MatrixAt m f j) (by norm_num) (rows m).col dh)
    linarith
  change ‖(t:ℂ) • adjoint (MatrixAt m) dh‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H.ht]
  linarith only [mul_le_mul_of_nonneg_left ha H.ht.le,mul_le_mul_of_nonneg_left hd H.ht.le,
    mul_le_mul_of_nonneg_right H.slope_small (norm_nonneg (drive U)),norm_nonneg (drive U)]

lemma correction_energy (hd : ‖drive U‖ ≤ 1/2) :
    l2 (T.correction H Complex.I) + l1 (realField (T.correction H Complex.I)) ≤
      moveCost K t * l2 (drive U) := by
  have h := T.move H hd I_disk
  let dh := change hk hu n (basePoint hk hu H Y).u (T.q Complex.I)
  have he : l2 (Complex.I • drive U) = l2 (drive U) := by simp [l2,norm_smul]
  have h₂ : l2 dh ≤ 16*tiltCost K^2*l2 (drive U) := by
    rw [← he]; exact h.tilt_energy H
  have h₁ : l1 (realField dh) ≤ 8*tiltSecond K*l2 (drive U) := by
    rw [← he]; exact h.real_tilt H (pure_drive _ _ Complex.I_re)
  change l2 ((t:ℂ) • adjoint (MatrixAt m) dh) +
    l1 (realField ((t:ℂ) • adjoint (MatrixAt m) dh)) ≤ _
  rw [l2_smul,realField_smul,realField_adj,l1_smul,abs_of_pos H.ht,moveCost]
  linarith only [mul_le_mul_of_nonneg_left ((rows m).adj_l2 dh) (sq_nonneg t),
    mul_le_mul_of_nonneg_left ((rows m).adj_l1 (realField dh)) H.ht.le,
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg t),mul_le_mul_of_nonneg_left h₁ H.ht.le]

lemma scalar_cost (hd : ‖drive U‖ ≤ 1/2) :
    ‖scalar hk hu t n (T.q Complex.I)‖ ≤ ‖scalar hk hu t n (liftArray (basePoint hk hu H Y).u)‖ *
      exp (scalarCost K t*l2 (drive U)) := by
  have h := (T.move H hd I_disk).scalar H (pure_drive _ _ Complex.I_re)
  have he : l2 (Complex.I • drive U) = l2 (drive U) := by simp [l2,norm_smul]
  rw [he] at h
  rw [scalar,scalar,norm_mul,norm_mul,mul_right_comm _ (‖peakFactor _ _‖)]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

include H in
lemma scalar_uniform (hd : ‖drive U‖ ≤ 1/2) {z : ℂ} (hz : z ∈ disk) :
    ‖scalar hk hu t n (T.q z)‖ ≤
      (exp (volumeCost m) * peak t ^ (edges (hex m)).card) *
        exp (scalarCost K t * (4*l2 (drive U))) := by
  have h := (T.relative H hd hz).scalar H (pure_drive _ _ (by simp))
  have he : l2 ((z-(z.re:ℂ)) • drive U) ≤ 4*l2 (drive U) := by
    have hh : ‖z-(z.re:ℂ)‖ ≤ 2 := by
      rw [show z-(z.re:ℂ) = z.im * Complex.I by linear_combination -Complex.re_add_im z,
        norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans (by simpa using (mem_ball.mp hz).le)
    simp only [l2,Pi.smul_apply,norm_smul,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (z-(z.re:ℂ))]) (l2_nonneg _)
  have ht := scalarCost_pos K H.ht
  have h' := (mul_le_mul_of_nonneg_right h (norm_nonneg (peakFactor (hex m) t)))
  rw [mul_right_comm _ (exp _)] at h'
  rw [scalar,norm_mul]
  apply h'.trans
  have hs := scalar_bound H (basePoint hk hu H (z.re • U + Y))
  rw [scalar,norm_mul] at hs
  exact mul_le_mul hs (exp_monotone (mul_le_mul_of_nonneg_left he ht.le))
    (exp_nonneg _) (by have := peak_pos H.ht; positivity)

end Trajectory
end Melting.Upper.Twist
