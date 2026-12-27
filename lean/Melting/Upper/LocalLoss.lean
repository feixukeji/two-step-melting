import Melting.Upper.Gradient

noncomputable section
open Orientation Real Finset
namespace Melting.Upper.Twist
open Gaussian

variable {m n : ℕ} {κ K t C r : ℝ} {hk : 1 ≤ κ} {hu : κ ≤ K}
    (H : Parameters K t C n) {Y : Field m}

def expenditure (m : ℕ) (r : ℝ) (R : Bonds m) (e : EdgeSet m) :=
  4*‖op (shift m r) e‖^2 + (2*‖R e‖^2 + ‖realPart (R e)‖)

def lossAt (m : ℕ) (r : ℝ) (R : Bonds m) (j : ℕ) (x : T) :=
  256*r^2*(j+2:ℝ)^4*decay m x^2 +
    ∑ e : EdgeSet m, if grid x (tail e) ≤ j+1 then expenditure m r R e else 0

lemma expenditure_nn (R : Bonds m) (r : ℝ) (e : EdgeSet m) :
    0 ≤ expenditure m r R e := by unfold expenditure; positivity

lemma loss_nn (R : Bonds m) (r : ℝ) (j : ℕ) (x : T) : 0 ≤ lossAt m r R j x :=
  add_nonneg (by positivity) (sum_nonneg fun i _ => by split; exact expenditure_nn _ _ _; exact le_rfl)

lemma pay (R : Bonds m) (r : ℝ) (j : ℕ) (x : T) (e : EdgeSet m) (he : grid x (tail e) ≤ j+1) :
    256*r^2*(j+2:ℝ)^4*decay m x^2 + expenditure m r R e ≤ lossAt m r R j x := by
  unfold lossAt
  apply add_le_add le_rfl
  have h (i : EdgeSet m) (_ : i ∈ univ) : 0 ≤
      if grid x (tail i) ≤ j+1 then expenditure m r R i else 0 := by
    split; exact expenditure_nn _ _ _; exact le_rfl
  simpa only [ite_eq_left he] using single_le_sum h (mem_univ e)

namespace Trajectory
variable (T : Trajectory hk hu n t Y (shift m r))

def loss (T : Trajectory hk hu n t Y (shift m r)) (H : Parameters K t C n)
    (j : ℕ) := lossAt m r (T.correction H Complex.I) j

lemma loss_real (j : ℕ) (x : Orientation.T) :
    ‖Cauchy.realArray (T.adjusted H (gauge m r) j x Complex.I) - (basePoint hk hu H Y).X‖ ≤
      T.loss H j x := by
  rw [pi_norm_le_iff_of_nonneg (show 0 ≤ T.loss H j x from loss_nn _ _ _ _)]
  intro e
  rw [Pi.sub_apply,Cauchy.realArray,adjusted,Pi.add_apply,liftArray,re_lift_add,add_sub_cancel_left,
    localShift]
  split
  next he =>
    rw [re_sub,show realPart (Complex.I • liftR (diff (shift m r) (gauge m r j x) e)) = 0 by
      rw [show (0:V) = (0,0) from rfl]; simp [realPart,liftR],zero_sub,norm_neg]
    apply le_trans _ (pay _ _ _ _ _ he)
    unfold expenditure
    exact le_add_of_nonneg_of_le (by positivity)
      (le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity)))
  · simpa [loss,realPart] using loss_nn (T.correction H Complex.I) r j x

lemma loss_imag (hm : Large m) {j : ℕ} (hj : j < layers m) (x : Orientation.T) :
    ‖Cauchy.imagArray (T.adjusted H (gauge m r) j x Complex.I)‖^2 ≤ T.loss H j x := by
  have h0 : 0 ≤ T.loss H j x := loss_nn _ _ _ _
  rw [← le_sqrt (norm_nonneg _) h0,pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  intro e
  rw [le_sqrt (norm_nonneg _) h0,Cauchy.imagArray,adjusted,Pi.add_apply,liftArray,im_lift_add]
  apply (pow_le_pow_left₀ (norm_nonneg _) (im_norm _) 2).trans
  rw [localShift]
  split
  next he =>
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    rw [norm_smul,Complex.norm_I,one_mul,norm_liftR]
    apply le_trans _ (pay _ _ _ _ _ he)
    unfold expenditure
    linarith only [discrepancy_sq hm r x j hj e he,
      sq_nonneg (‖diff (shift m r) (gauge m r j x) e‖ - ‖T.correction H Complex.I e‖),
      norm_nonneg (realPart (T.correction H Complex.I e))]
  · simp [h0]

lemma cost_layer (hm : Large m) (hr : |r| ≤ 1/512) {j : ℕ} (hj : j < layers m)
    (i : Obj m) :
    (layer hk hu n t j i (T.adjusted H (gauge m r) j (pole i) Complex.I)).re -
      (layer hk hu n t j i (liftArray (basePoint hk hu H Y).X)).re ≤
        20*envelope j i * T.loss H j (pole i) := by
  let x := pole i
  let w := T.localShift H (gauge m r) j x Complex.I
  let X := T.adjusted H (gauge m r) j x Complex.I
  have hs : ‖w‖ ≤ 1/4 := T.shift_bound H (shift_admissible hm hr) hj _ I_disk
  have he : ‖Cauchy.realArray X-(basePoint hk hu H Y).X‖ ≤ 1/4 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro e
    rw [Pi.sub_apply,Cauchy.realArray]
    change ‖realPart (liftR _ + w e) - _‖ ≤ _
    rw [re_lift_add,add_sub_cancel_left]
    exact ((re_norm _).trans (norm_le_pi_norm _ _)).trans hs
  have hi : ‖Cauchy.imagArray X‖ ≤ 1/4 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro e
    change ‖imaginary (liftR _ + w e)‖ ≤ _
    rw [im_lift_add]
    exact ((im_norm _).trans (norm_le_pi_norm _ _)).trans hs
  have hc := ((le_abs_self _).trans ((layer_controlled hk hu H j i).cost X _ he hi))
  apply hc.trans
  have hu' := envelope_pos j i
  apply (add_le_add (mul_le_mul_of_nonneg_left (T.loss_imag H hm hj x) (by positivity :
    0 ≤ 16*envelope j i)) (mul_le_mul_of_nonneg_left (T.loss_real H j x)
      (by positivity : 0 ≤ 4*envelope j i))).trans
  exact le_of_eq (by unfold x; ring)

end Trajectory
end Melting.Upper.Twist
