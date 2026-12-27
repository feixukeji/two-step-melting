import Melting.Upper.Correction

/-! A separate gradient is allowed for each pole and truncation radius.
Bonds not read by a term are held at their real base value. -/
noncomputable section
open Orientation Real Finset Metric
namespace Melting.Upper.Twist
open Gaussian
variable {m n : ℕ} {κ K C t : ℝ} {hk : 1 ≤ κ} {hu : κ ≤ K} (H : Parameters K t C n)

abbrev GaugeChoice (m : ℕ) := ℕ → T → Disp (hex m)
def diff (U : Field m) (v : Disp (hex m)) (e : EdgeSet m) := D U e - link v e

structure Admissible (U : Field m) (g : GaugeChoice m) : Prop where
  small : ‖drive U‖ ≤ 1/16
  local_bound : ∀ j < layers m, ∀ x, ∀ e : EdgeSet m, grid x (tail e) ≤ j+1 →
    ‖diff U (g j x) e‖ ≤ 1/16

variable {Y U : Field m} {g : GaugeChoice m}

lemma Admissible.half (h : Admissible U g) : ‖drive U‖ ≤ 1/2 := by linarith [h.small]

lemma link_scale (a : ℝ) (v : Disp (hex m)) (e : Edge) :
    link (a • v) e = a • link v e := by
  unfold link zeroExtend
  split <;> split <;> simp [smul_sub]

namespace Trajectory

variable (T : Trajectory hk hu n t Y U)

def localShift (T : Trajectory hk hu n t Y U) (H : Parameters K t C n) (g : GaugeChoice m)
    (j : ℕ) (x : Orientation.T) (z : ℂ) (e : EdgeSet m) : CV :=
  if grid x (tail e) ≤ j+1 then z • liftR (diff U (g j x) e) - T.correction H z e else 0

def adjusted (T : Trajectory hk hu n t Y U) (H : Parameters K t C n) (g : GaugeChoice m)
    (j : ℕ) (x : Orientation.T) (z : ℂ) : Bonds m :=
  liftArray (basePoint hk hu H Y).X + T.localShift H g j x z

lemma shift_bound (h : Admissible U g) {j : ℕ} (hj : j < layers m) (x : Orientation.T)
    {z : ℂ} (hz : z ∈ disk) : ‖T.localShift H g j x z‖ ≤ 1/4 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro e
  rw [localShift]
  split
  next he =>
    have h₁ := (norm_le_pi_norm _ e).trans ((T.correction_small H hz).trans h.small)
    have hz' : ‖z‖ ≤ 2 := by simpa using (mem_ball.mp hz).le
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_liftR]
    linarith only [h₁,mul_le_mul hz' (h.local_bound _ hj x e he) (norm_nonneg _) (by norm_num)]
  · simp

lemma thin (h : Admissible U g) {j : ℕ} (hj : j < layers m) (x : Orientation.T)
    {z : ℂ} (hz : z ∈ disk) : Thin (T.adjusted H g j x z) := by
  intro e
  rw [adjusted,Pi.add_apply,liftArray,im_lift_add]
  exact ((im_norm _).trans (norm_le_pi_norm _ _)).trans
    ((T.shift_bound H h hj x hz).trans (by norm_num))

lemma adjusted_holo (g : GaugeChoice m) (j : ℕ) (x : Orientation.T) :
    DifferentiableOn ℂ (T.adjusted H g j x) disk := by
  have hc : DifferentiableOn ℂ (T.correction H) disk := by
    have hd := (tiltArray_holo hk hu isOpen_ball T.holo T.tube).sub
      (differentiableOn_const (tiltArray hk hu n (liftArray (basePoint hk hu H Y).u)))
    exact ((adjoint (MatrixAt m)).differentiable.comp_differentiableOn hd).const_smul (t:ℂ)
  apply DifferentiableOn.add (differentiableOn_const _)
  apply differentiableOn_pi.mpr
  intro e
  by_cases he : grid x (tail e) ≤ j+1
  · simp only [localShift,ite_eq_left he]
    exact DifferentiableOn.sub (by fun_prop) (differentiableOn_pi.mp hc e)
  · simp only [localShift,ite_eq_right he]
    exact differentiableOn_const _

lemma layer_holomorphic (h : Admissible U g) {j : ℕ} (hj : j < layers m) (i : Obj m) :
    DifferentiableOn ℂ (fun z => layer hk hu n t j i (T.adjusted H g j (pole i) z)) disk := by
  apply layer_holo hk hu H isOpen_ball (T.adjusted_holo H _ _ _)
    (fun _ hz => T.thin H h hj _ hz) (R := ‖liftArray (basePoint hk hu H Y).X‖+1/4)
  intro z hz
  exact (norm_add_le _ _).trans (add_le_add le_rfl (T.shift_bound H h hj _ hz))

lemma layer_on_real (g : GaugeChoice m) (j : ℕ) (i : Obj m) (r : ℝ) (hr : (r:ℂ) ∈ disk) :
    layer hk hu n t j i (T.adjusted H g j (pole i) r) =
      layer hk hu n t j i (liftArray (basePoint hk hu H (r • U+Y)).X) := by
  rw [← (T.real_value H r hr).2]
  apply layer_gradient hk hu _ _ _ _ _ _ ((-r) • g j (pole i))
  intro e he
  rw [T.displacement H,adjusted,Pi.add_apply,localShift,ite_eq_left he,
    Pi.sub_apply,Pi.add_apply,Pi.smul_apply,link_scale,diff,raw,liftArray,liftR_sub,smul_sub]
  have hh (v : V) : liftR ((-r) • v) = -((r:ℂ) • liftR v) := by
    ext <;> simp [liftR]
  rw [hh,liftArray]
  abel

def Vlog (T : Trajectory hk hu n t Y U) (H : Parameters K t C n) (g : GaugeChoice m) (z : ℂ) :=
  ∑ j ∈ range (layers m), ∑ i : Obj m, layer hk hu n t j i (T.adjusted H g j (pole i) z)

lemma Vlog_holo (h : Admissible U g) : DifferentiableOn ℂ (T.Vlog H g) disk :=
  DifferentiableOn.fun_sum fun _ hj => DifferentiableOn.fun_sum fun i _ =>
    T.layer_holomorphic H h (mem_range.mp hj) i

lemma Vlog_real (g : GaugeChoice m) (r : ℝ) (hr : (r:ℂ) ∈ disk) :
    T.Vlog H g r = initialLog hk hu n t (layers m) (basePoint hk hu H (r • U+Y)).X :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => T.layer_on_real H _ _ _ _ hr

lemma Vlog_bounded (h : Admissible U g) {z : ℂ} (hz : z ∈ disk) :
    ‖T.Vlog H g z‖ ≤ layers m * volumeCost m := by
  rw [Vlog]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _j ∈ range (layers m), volumeCost m)
  · apply sum_le_sum
    intro j hj
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    apply (layer_bound hk hu H (T.thin H h (mem_range.mp hj) _ hz) _ _).trans
    exact mul_le_of_le_one_right (budget_pos _) (exp_le_one_iff.mpr (by simp))
  simp

end Trajectory
end Melting.Upper.Twist
