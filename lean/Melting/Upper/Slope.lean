import Melting.Upper.GlobalLimit

/-! Lipschitz control throughout a complex tube by Cauchy's inequality on
straight lines. No bound on the real part is used. -/
noncomputable section
open Orientation Real Filter Metric
namespace Melting.Upper

variable {κ K : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K)

def tilt (hk : 1 ≤ κ) (hu : κ ≤ K) (v : CV) := (globalChart hk hu v).1

lemma tilt_real (x : V) : tilt hk hu (liftR x) = liftR (inverseMean hk x) := by
  rw [tilt,globalChart_real]

lemma tilt_local {v : CV} (g : V) (h : ‖v-liftR (mean κ g)‖ ≤ chartRadius K/3) :
    ‖tilt hk hu v - liftR g‖ ≤ tiltCost K * ‖v-liftR (mean κ g)‖ := by
  obtain ⟨c⟩ := chart_exists hk hu g
  rw [tilt,globalChart_eq hk hu c h]
  exact c.bound _ (h.trans (by linarith [chart_pos K]))

def width (K : ℝ) := chartRadius K / 12
lemma width_pos (K : ℝ) : 0 < width K := div_pos (chart_pos K) (by norm_num)

private lemma line_deriv (x y : CV) (t : ℂ)
    (him : ‖imaginary (y+t • (x-y))‖ ≤ width K) (hne : x ≠ y) :
    let F := fun z : ℂ => tilt hk hu (y + z • (x-y))
    DifferentiableAt ℂ F t ∧ ‖deriv F t‖ ≤ 2*tiltCost K*‖x-y‖ := by
  intro F
  let f := fun z : ℂ => y + z • (x-y)
  let g := inverseMean hk (realPart (f t))
  let R := width K / ‖x-y‖
  have hx := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hw := width_pos K
  have hr : 0 < R := div_pos hw hx
  have h (z : ℂ) (hz : z ∈ closedBall t R) :
      ‖f z-liftR (mean κ g)‖ ≤ 2*width K := by
    have hd : ‖f z - f t‖ ≤ width K := by
      unfold f
      rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,← dist_eq_norm]
      exact (le_div_iff₀ hx).mp (mem_closedBall.mp hz)
    have h0 : ‖f t - liftR (mean κ g)‖ ≤ width K := by
      unfold g
      rw [inverse_mean]
      exact (proj_norm _).le.trans him
    linarith only [hd,h0,norm_sub_le_norm_sub_add_norm_sub (f z) (f t) (liftR (mean κ g))]
  have hc : 2*width K < chartRadius K/3 := by unfold width; linarith [chart_pos K]
  have hf : DifferentiableOn ℂ F (ball t R) := by
    have hh := globalChart_holo hk hu isOpen_ball
      (show DifferentiableOn ℂ f (ball t R) by unfold f; fun_prop)
      (fun z hz => (imaginary_le _ _).trans_lt ((h z (ball_subset_closedBall hz)).trans_lt hc))
    exact hh.fst
  have hf' : DifferentiableOn ℂ F (closedBall t R) := by
    intro z hz
    have he : ‖imaginary (f z)‖ < chartRadius K / 3 :=
      (imaginary_le _ _).trans_lt ((h z hz).trans_lt hc)
    let U := {w | ‖imaginary (f w)‖ < chartRadius K / 3}
    have ho : IsOpen U := isOpen_lt (by unfold imaginary f; fun_prop) continuous_const
    have hh := (globalChart_holo hk hu ho
      (show DifferentiableOn ℂ f U by unfold f; fun_prop) (fun _ h => h)).fst
    exact (hh.differentiableAt (ho.mem_nhds he)).differentiableWithinAt
  refine ⟨hf.differentiableAt (ball_mem_nhds _ hr),?_⟩
  have hb (z : ℂ) (hz : z ∈ sphere t R) :
      ‖F z-liftR g‖ ≤ tiltCost K * (2*width K) := by
    have ht := h z (sphere_subset_closedBall hz)
    exact (tilt_local hk hu g (ht.trans hc.le)).trans
      (mul_le_mul_of_nonneg_left ht (tilt_pos K).le)
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ((hf'.sub (differentiableOn_const (liftR g))).mono
      (closure_ball_subset_closedBall (x := t) (ε := R)) |>.diffContOnCl) hb
  change ‖deriv (fun z => F z - liftR g) t‖ ≤ _ at hh
  rw [deriv_sub_const] at hh
  apply hh.trans
  unfold R
  exact le_of_eq (by field_simp)

theorem tilt_lipschitz {x y : CV} (hx : ‖imaginary x‖ ≤ width K)
    (hy : ‖imaginary y‖ ≤ width K) :
    ‖tilt hk hu x - tilt hk hu y‖ ≤ 2*tiltCost K*‖x-y‖ := by
  by_cases he : x = y
  · simp [he]
  have him (t : ℂ) (ht : t ∈ segment ℝ (0:ℂ) 1) :
      ‖imaginary (y + t • (x-y))‖ ≤ width K := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := ht
    have eq : imaginary (y + (a • (0:ℂ)+b • (1:ℂ)) • (x-y)) =
        a • imaginary y + b • imaginary x := by
      rw [show a = 1-b by linarith]
      ext <;> simp [imaginary,Complex.real_smul] <;> ring
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    linarith only [mul_le_mul_of_nonneg_left hy ha,mul_le_mul_of_nonneg_left hx hb,
      congrArg (fun s => s * width K) hab]
  have h := (convex_segment (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := fun t : ℂ => tilt hk hu (y+t • (x-y)))
    (fun t ht => (line_deriv hk hu x y t (him t ht) he).1)
    (fun t ht => (line_deriv hk hu x y t (him t ht) he).2)
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  simpa using h

end Melting.Upper
