import Melting.Upper.BasePoint
import Melting.Upper.Trace

/-! Analytic continuation along one curl-small direction. At arbitrary
complex times the reference for the modulus is the real part of the line. -/
noncomputable section
open Orientation Real Metric
namespace Melting.Upper.Twist
open Gaussian

variable {m n : ℕ} {κ K t C : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K) (H : Parameters K t C n)

def drive (U : Field m) := incidence (MatrixAt m) (raw U)
def axisLine (Y U : Field m) (z : ℂ) := z • raw U + raw Y

lemma raw_real (Y U : Field m) (r : ℝ) :
    axisLine Y U r = raw (r • U+Y) := by
  simp only [axisLine,raw,D_line]
  funext e; simp [liftArray,liftR]

lemma pure_drive (U : Field m) (z : ℂ) (hz : z.re = 0) :
    realField (z • drive U) = 0 := by
  unfold drive raw
  rw [incidence_real]
  funext f
  simp [realField,proj,liftArray,liftR,realPart,hz]

structure Trajectory (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (Y U : Field m) where
  q : ℂ → Faces m
  holo : DifferentiableOn ℂ q disk
  eqn : ∀ z ∈ disk, centeredAt hk hu t n (axisLine Y U z) (q z)
  tube : ∀ z ∈ disk, InTube n K (q z)

variable {hk : 1 ≤ κ} {hu : κ ≤ K} {Y U : Field m}

lemma drive_small (h : ‖drive U‖ ≤ 1/2) {z : ℂ} (hz : z ∈ disk) : ‖z • drive U‖ ≤ 1 := by
  have he : ‖z‖ ≤ 2 := by simpa using (mem_ball.mp hz).le
  rw [norm_smul]
  exact (mul_le_mul he h (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

include H in
lemma trajectory_exists (hk : 1 ≤ κ) (hu : κ ≤ K) (Y : Field m)
    (h : ‖drive U‖ ≤ 1/2) : Nonempty (Trajectory hk hu n t Y U) := by
  let a := fun f => ∑ e, MatrixAt m f e • D Y e
  let b := fun z : ℂ => z • drive U
  have hm := coarse_small (hex m) K H.ht H.hn H.width_ok H.row
  obtain ⟨_,q,hq,_,he⟩ := hm.simultaneous hk hu a (s := disk) isOpen_ball b
    (by unfold b; fun_prop) (fun _ hz => drive_small h hz)
  refine ⟨⟨q,hq,fun z hz => ?_,fun z hz => (he z hz).2.2⟩⟩
  have ha : incidence (MatrixAt m) (raw Y) = liftArray a := incidence_real _ _
  rw [centeredAt,axisLine,map_add,map_smul,ha,add_comm]
  exact (he z hz).1

namespace Trajectory

variable (T : Trajectory hk hu n t Y U) {z : ℂ}

def X (T : Trajectory hk hu n t Y U) (z : ℂ) :=
  translated hk hu t n (axisLine Y U z) (T.q z)

lemma x_holo : DifferentiableOn ℂ T.X disk := by
  have hd := (adjoint (MatrixAt m)).differentiable.comp_differentiableOn
    (tiltArray_holo hk hu isOpen_ball T.holo T.tube)
  have he : DifferentiableOn ℂ (axisLine Y U) disk := by unfold axisLine; fun_prop
  exact he.sub (hd.const_smul (t:ℂ))

lemma scalar_holomorphic : DifferentiableOn ℂ (fun z => scalar hk hu t n (T.q z)) disk :=
  (scalar_holo hk hu (MatrixAt m) t isOpen_ball T.q T.holo T.tube).mul_const _

include H

lemma real_value (r : ℝ) (hr : (r:ℂ) ∈ disk) :
    let p := basePoint hk hu H (r • U + Y)
    T.q r = liftArray p.u ∧ T.X r = liftArray p.X := by
  intro p
  have he := T.eqn _ hr
  rw [raw_real] at he
  have hq := center_unique H he p.center (T.tube _ hr) (tube_real _ _ _)
  exact ⟨hq,by rw [X,hq,raw_real]; exact p.shift.symm⟩

lemma move (h : ‖drive U‖ ≤ 1/2) (hz : z ∈ disk) :
    Motion hk hu n t (MatrixAt m) (basePoint hk hu H Y).u (T.q z) (z • drive U) := by
  let p := basePoint hk hu H Y
  have hq := center_diff H (T.eqn z hz) p.center (T.tube z hz) (tube_real _ _ _)
  have hc : incidence (MatrixAt m) (axisLine Y U z - raw Y) = z • drive U := by
    rw [axisLine,add_sub_cancel_right,map_smul]; rfl
  rw [hc] at hq
  have h0 : ‖z • drive U‖ ≤ 1 := drive_small h hz
  refine ⟨rows m,hq.trans (by linarith),?_⟩
  unfold change
  rw [← hc,map_sub,map_sub]
  exact (congrArg₂ (· - ·) (T.eqn z hz) p.center).trans (by abel)

lemma relative (h : ‖drive U‖ ≤ 1/2) (hz : z ∈ disk) :
    Motion hk hu n t (MatrixAt m) (basePoint hk hu H (z.re • U+Y)).u
      (T.q z) ((z-(z.re:ℂ)) • drive U) := by
  let p := basePoint hk hu H (z.re • U+Y)
  have hc : incidence (MatrixAt m) (axisLine Y U z-raw (z.re • U+Y)) = (z-(z.re:ℂ)) • drive U := by
    rw [← raw_real,axisLine,axisLine,add_sub_add_right_eq_sub,← sub_smul,map_smul]; rfl
  have hq := center_diff H (T.eqn z hz) p.center (T.tube z hz) (tube_real _ _ _)
  rw [hc] at hq
  have he : z-(z.re:ℂ) ∈ disk := by
    have h₁ : z-(z.re:ℂ) = z.im * Complex.I := by linear_combination -Complex.re_add_im z
    have ht : ‖z‖ < 2 := by simpa using mem_ball.mp hz
    rw [disk,mem_ball,dist_zero_right,h₁,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm z).trans_lt ht
  refine ⟨rows m,hq.trans (by linarith [drive_small h he]),?_⟩
  unfold change
  rw [← hc,map_sub,map_sub]
  exact (congrArg₂ (· - ·) (T.eqn z hz) p.center).trans (by abel)

end Trajectory
end Melting.Upper.Twist
