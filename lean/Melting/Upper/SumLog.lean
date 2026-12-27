import Melting.Upper.LocalLoss

/-! Sum the local analytic cost by the chosen support vertex.
An exponential propagation factor pays for all powers of the radius. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper.Twist
open Gaussian

def moment4 := ∑' j : ℕ, exp (-(j:ℝ))*(j+2:ℝ)^4
lemma moment4_summable : Summable (fun j : ℕ => exp (-(j:ℝ))*(j+2:ℝ)^4) := by
  have hs := (summable_geometric_of_lt_one (exp_nonneg (-(1:ℝ)/2))
    (exp_lt_one_iff.mpr (by norm_num : -(1:ℝ)/2 < 0))).mul_left (384*exp 1)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hs
  intro j
  have he := pow_div_factorial_le_exp (((j:ℝ)+2)/2) (by positivity) 4
  norm_num [Nat.factorial] at he
  rw [← exp_nat_mul, mul_assoc,← exp_add,show 1+(j:ℝ)*(-1/2) =
    -(j:ℝ)+((j:ℝ)+2)/2 by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_left he (exp_nonneg (-(j:ℝ)))]

lemma moment4_pos : 0 < moment4 := by
  exact lt_of_lt_of_le (by norm_num) (moment4_summable.le_tsum 0 (by intros; positivity))

def fieldCost (K t : ℝ) := 4*14*3456 + 2*moveCost K t*17280
def logCost (K t : ℝ) := 20*moment4*(256*18+4*fieldCost K t)
lemma fieldCost_pos (K : ℝ) {t : ℝ} (ht : 0 < t) : 0 < fieldCost K t := by
  have h := moveCost_pos K ht
  unfold fieldCost; positivity
lemma logCost_pos (K : ℝ) {t : ℝ} (ht : 0 < t) : 0 < logCost K t := by
  have := moment4_pos
  have h := fieldCost_pos K ht
  unfold logCost; positivity

variable {m n : ℕ} {κ K t C r : ℝ} {hk : 1 ≤ κ} {hu : κ ≤ K}
    (H : Parameters K t C n) {Y : Field m}

namespace Trajectory
variable (T : Trajectory hk hu n t Y (shift m r))

lemma expense (hm : Large m) (hr : |r| ≤ 1/512) :
    ∑ e, expenditure m r (T.correction H Complex.I) e ≤
      fieldCost K t * r^2 * (1+log m) := by
  have h := T.correction_energy H (shift_admissible hm hr).half
  have ho := op_energy (shift m r)
  have h₀ := l1_nonneg (realField (T.correction H Complex.I))
  have h₂ := (cost hm r)
  have hh := mul_le_mul_of_nonneg_left (drive_l2 hm r) (moveCost_pos K H.ht).le
  simp only [l1,l2,realField,proj,norm_liftR,liftArray,expenditure,sum_add_distrib,
    ← mul_sum,fieldCost] at h ho h₀ hh ⊢
  linarith only [ho,h₂,h,h₀,hh]

lemma sum_loss (hm : Large m) (hr : |r| ≤ 1/512) (j : ℕ) :
    ∑ i : Obj m, budget i * T.loss H j (pole i) ≤
      (j+2:ℝ)^4 * ((256*18+4*fieldCost K t)*r^2*(1+log m)) := by
  apply (sum_budget m (T.loss H j) (fun _ => loss_nn _ _ _ _)).trans
  let R := T.correction H Complex.I
  have hh := count_near (j+1) (square 0 (m+1)) (fun e : EdgeSet m => tail e)
    (expenditure m r R) (expenditure_nn R r)
  have he : ((2:ℝ)*(↑(j+1:ℕ))+1)^2 ≤ 4*(j+2:ℝ)^4 := by
    push_cast
    have h₀ : (2:ℝ)*(j+1)+1 ≤ 2*(j+2:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    apply (pow_le_pow_left₀ (by positivity) h₀ 2).trans
    exact le_of_eq (by ring)
  apply le_trans (b := (256*r^2*(j+2:ℝ)^4)*(18*(1+log m)) +
      4*(j+2:ℝ)^4*(fieldCost K t * r^2 * (1+log m)))
  · simp only [loss,lossAt,sum_add_distrib,← mul_sum]
    apply add_le_add (mul_le_mul_of_nonneg_left (decay_sum_log hm) (by positivity))
    apply hh.trans
    exact mul_le_mul he (T.expense H hm hr) (sum_nonneg (fun _ _ => expenditure_nn _ _ _))
      (by positivity)
  exact le_of_eq (by ring)

lemma sum_level (hm : Large m) (hr : |r| ≤ 1/512) {j : ℕ} (hj : j < layers m) :
    (∑ i : Obj m, layer hk hu n t j i (T.adjusted H (gauge m r) j (pole i) Complex.I)).re -
    (∑ i : Obj m, layer hk hu n t j i (liftArray (basePoint hk hu H Y).X)).re ≤
      exp (-(j:ℝ))*(j+2:ℝ)^4 * (20*(256*18+4*fieldCost K t)*r^2*(1+log m)) := by
  rw [Complex.re_sum,Complex.re_sum,← sum_sub_distrib]
  apply (sum_le_sum (fun i _ => T.cost_layer H hm hr hj i)).trans
  have he (i : Obj m) : 20*envelope j i*T.loss H j (pole i) =
      20*exp (-(j:ℝ))*(budget i*T.loss H j (pole i)) := by unfold envelope; ring
  simp_rw [he,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (T.sum_loss H hm hr j) (by positivity :
    0 ≤ 20*exp (-(j:ℝ)))).trans
  exact le_of_eq (by ring)

theorem Vlog_cost (hm : Large m) (hr : |r| ≤ 1/512) :
    (T.Vlog H (gauge m r) Complex.I).re ≤
      log (Z hk hu n t (basePoint hk hu H Y).X) + 1 + logCost K t*r^2*(1+log m) := by
  have hv := initial_bound hk hu H hm (basePoint hk hu H Y).X
  apply le_trans _ (add_le_add hv le_rfl)
  rw [← sub_le_iff_le_add',Vlog,initialLog,Complex.re_sum,Complex.re_sum,← sum_sub_distrib]
  apply (sum_le_sum (fun j hj => T.sum_level H hm hr (mem_range.mp hj))).trans
  rw [← sum_mul]
  have he : (∑ j ∈ range (layers m), exp (-(j:ℝ))*(j+2:ℝ)^4) ≤ moment4 :=
    moment4_summable.sum_le_tsum _ (by intros; positivity)
  have hl := log_nonneg (show 1 ≤ (m:ℝ) by linarith [hm.1])
  have hc := fieldCost_pos K H.ht
  apply (mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ 20*(256*18+4*fieldCost K t)*r^2*(1+log m))).trans
  exact le_of_eq (by unfold logCost; ring)

end Trajectory
end Melting.Upper.Twist
