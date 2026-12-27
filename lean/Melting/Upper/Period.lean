import Melting.Upper.Heat

/-! A version of the small uncovered-edge bound sufficient for the expansion.
A Cauchy disk of radius R gives O(1/R) once t ≥ (2R+4)^2.
No Fourier identity for the triangular lattice is required. -/
noncomputable section
open Orientation Real Metric
namespace Melting.Upper

variable {t R : ℝ}

lemma theta_bound (ht : 0 < t) (w : CV) (hw : ‖imaginary w‖^2 ≤ t) :
    ‖thetaSum t w‖ ≤ exp 2 * peak t := by
  let x := realPart w
  apply le_trans _ (mul_le_mul_of_nonneg_left (theta_le_peak ht x) (exp_nonneg _))
  apply (heat_sum ht w).norm_le_of_bounded ((theta_real ht x).2.mul_left _)
  intro i
  simp only [liftHeat,bell_norm,re_lift_add,im_lift_add]
  have he : imaginary (liftR x) = 0 := by simp [imaginary,liftR]
  have he' : realPart (liftR x) = realPart w := by simp [x,realPart,liftR]
  rw [he,he',← exp_add,exp_le_exp]
  have h0 : metricSq 0 = 0 := by simp [metricSq]
  rw [h0,add_zero,← sub_nonpos]
  field_simp
  linarith only [metric_upper (imaginary w),hw,ht]

lemma theta_shift (hR : 0 < R) (ht : (2*R+4)^2 ≤ t) (x : V) (v : CV) (hv : ‖v‖ ≤ 2) :
    ‖thetaSum t (liftR x+v) - thetaSum t (liftR x)‖ ≤ exp 2 * peak t / R := by
  have hp : 0 < t := (show 0 < (2*R+4)^2 by positivity).trans_le ht
  let f := fun z : ℂ => liftR x + z • v
  let U := ball (0:ℂ) (R+2)
  have hu : IsOpen U := isOpen_ball
  have hb (z : ℂ) (hz : z ∈ U) : ‖z • v‖ ≤ 2*R+4 := by
    rw [norm_smul]
    have hz' : ‖z‖ < R+2 := by simpa [U] using hz
    nlinarith [norm_nonneg z]
  have hh : DifferentiableOn ℂ (fun z => thetaSum t (f z)) U := by
    refine theta_holo hp hu (by unfold f; fun_prop) (R := ‖liftR x‖+(2*R+4)) ?_
    intro z hz
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hb _ hz))
  have hs (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) : closedBall z R ⊆ U := by
    intro y hy
    rw [mem_closedBall] at hz hy
    apply mem_ball.mpr
    linarith [dist_triangle y z 0]
  have hd (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
      ‖deriv (fun u => thetaSum t (f u)) z‖ ≤ exp 2 * peak t / R := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
      (hh.mono (closure_ball_subset_closedBall.trans (hs z hz))).diffContOnCl
    intro u hu'
    apply theta_bound hp
    rw [show f u = _ from rfl,im_lift_add]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((im_norm _).trans
      (hb u (hs z hz (sphere_subset_closedBall hu')))) 2).trans ht
  have h := (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := fun z => thetaSum t (f z))
    (fun z hz => hh.differentiableAt (hu.mem_nhds (hs z hz (mem_closedBall_self hR.le)))) hd
    (mem_closedBall_self zero_le_one) (show (1:ℂ) ∈ closedBall (0:ℂ) 1 by simp)
  simpa [f] using h

lemma theta_near (hR : 0 < R) (ht : (2*R+4)^2 ≤ t) (w : CV) (hw : ‖imaginary w‖ ≤ 1)
    (x : V) : ‖thetaSum t w - thetaSum t (liftR x)‖ ≤ exp 2 * peak t / R := by
  obtain ⟨i,hi⟩ := reduce_cell (realPart w-x)
  let v := w - liftR x - liftR (vec i)
  have hv : ‖v‖ ≤ 2 := by
    have he : v = (w - proj w) + liftR (realPart w-x-vec i) := by
      simp only [liftR_sub,proj,v]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    rw [proj_norm,norm_liftR]
    linarith
  have he : thetaSum t w = thetaSum t (liftR x + v) := by
    rw [← theta_periodic t (liftR x + v) i]
    congr 1
    unfold v; abel
  rw [he]
  exact theta_shift hR ht x v hv

def deltaEdge (t : ℝ) (w : CV) := thetaSum t w / (peak t:ℂ) - 1

theorem small_periodization (hR : 0 < R) (ht : (2*R+4)^2 ≤ t) (w : CV)
    (hw : ‖imaginary w‖ ≤ 1) : ‖deltaEdge t w‖ ≤ 2*exp 2/R := by
  have hp : 0 < t := (show 0 < (2*R+4)^2 by positivity).trans_le ht
  have hm := peak_pos hp
  let D := exp 2 * peak t / R
  have hd : 0 < D := by unfold D; positivity
  have he : peak t - D < peak t := by linarith
  obtain ⟨y,⟨x,rfl⟩,hy⟩ := exists_lt_of_lt_csSup
    (s := Set.range (fun x => ‖thetaSum t (liftR x)‖)) (Set.range_nonempty _) he
  have h₁ := theta_near hR ht w hw x
  have h₂ : ‖thetaSum t (liftR x) - (peak t:ℂ)‖ ≤ D := by
    rw [(theta_real hp x).1,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (theta_le_peak hp x))]
    linarith
  rw [deltaEdge,div_sub_one (by exact_mod_cast hm.ne'),norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hm,div_le_iff₀ hm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (thetaSum t (liftR x)) _).trans
  apply (add_le_add h₁ h₂).trans
  exact le_of_eq (by unfold D; ring)

theorem choose_heat (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t ≥ T, ∀ w, ‖imaginary w‖ ≤ 1 → ‖deltaEdge t w‖ ≤ ε := by
  let R := 2*exp 2/ε
  have hR : 0 < R := by unfold R; positivity
  refine ⟨max 1 ((2*R+4)^2),le_max_left _ _,?_⟩
  intro t ht w hw
  apply (small_periodization hR ((le_max_right _ _).trans ht) w hw).trans
  unfold R
  rw [div_div_eq_mul_div]
  exact le_of_eq (by field_simp)

end Melting.Upper
