import Melting.Upper.Slope
import Mathlib.Analysis.Complex.RealDeriv

/-! Scalar bounds for analytic displacements. Along an imaginary direction
the real part has no linear cost. All Cauchy circles are local. -/
noncomputable section
open Metric Filter Real
open scoped Topology
namespace Melting.Upper.Cauchy

variable {f : ℂ → ℂ} {M : ℝ}

lemma derivative_real (hd : DifferentiableAt ℂ f 0) (hr : ∀ x : ℝ, |x| < 1 → (f x).im = 0) :
    (deriv f 0).im = 0 := by
  have hh : HasDerivAt f (deriv f 0) ((0:ℝ):ℂ) := by simpa using hd.hasDerivAt
  have he : (fun x : ℝ => ((f x).re:ℂ)) =ᶠ[𝓝 0] fun x : ℝ => f x := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with x hx
    exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hr x (by simpa using hx)))
  have h := hh.real_of_complex.ofReal_comp.unique (hh.comp_ofReal.congr_of_eventuallyEq he)
  exact Complex.conj_eq_iff_im.mp (Complex.conj_eq_iff_re.mpr h)

lemma cauchy_bound (hd : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ M) {x : ℂ} (hx : ‖x‖ ≤ 1/2) :
    ‖deriv f x‖ ≤ 4*M := by
  have hs : closedBall x (1/4) ⊆ ball (0:ℂ) 1 := by
    intro y hy
    rw [mem_closedBall] at hy
    rw [mem_ball,dist_zero_right]
    linarith [norm_le_norm_sub_add y x,dist_eq_norm y x]
  apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1/4) (hd.mono (closure_ball_subset_closedBall.trans hs)).diffContOnCl
    (fun z hz => hb z (hs (sphere_subset_closedBall hz)))).trans
  exact le_of_eq (by ring)

lemma second_bound (hd : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ M) {x : ℂ} (hx : ‖x‖ ≤ 1/4) :
    ‖deriv (deriv f) x‖ ≤ 16*M := by
  have hs : closedBall x (1/4) ⊆ closedBall (0:ℂ) (1/2) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    rw [mem_closedBall,dist_zero_right]
    linarith [norm_le_norm_sub_add y x]
  have hi := hs.trans (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1))
  apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1/4)
    ((hd.deriv isOpen_ball).mono (closure_ball_subset_closedBall.trans hi)).diffContOnCl
    (fun z hz => cauchy_bound hd hb
      (show ‖z‖ ≤ 1/2 by simpa using hs (sphere_subset_closedBall hz)))).trans
  exact le_of_eq (by ring)

lemma linear (hd : DifferentiableOn ℂ f (ball 0 1)) (hb : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ M)
    {x : ℂ} (hx : ‖x‖ ≤ 1/2) : ‖f x-f 0‖ ≤ 4*M*‖x‖ := by
  have hs := closedBall_subset_ball (x := (0:ℂ)) (by norm_num : (1:ℝ)/2 < 1)
  have h := (convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun _ h => hd.differentiableAt (isOpen_ball.mem_nhds (hs h)))
    (fun y hy => cauchy_bound hd hb (x := y) (by simpa using hy))
    (mem_closedBall_self (by norm_num)) (show x ∈ closedBall (0:ℂ) (1/2) by simpa using hx)
  rwa [sub_zero] at h

lemma quadratic (hd : DifferentiableOn ℂ f (ball 0 1)) (hb : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ M)
    {x : ℂ} (hx : ‖x‖ ≤ 1/4) : ‖f x-f 0-x*deriv f 0‖ ≤ 16*M*‖x‖^2 := by
  have hs := closedBall_subset_ball (x := (0:ℂ)) (by norm_num : (1:ℝ)/4 < 1)
  have hh := closedBall_subset_closedBall (x := (0:ℂ)) hx
  have h₀ : 0 ≤ M := (norm_nonneg _).trans (hb _ (mem_ball_self one_pos))
  have he (y : ℂ) (hy : y ∈ closedBall (0:ℂ) ‖x‖) :
      ‖deriv f y-deriv f 0‖ ≤ 16*M*‖x‖ := by
    have h := (convex_closedBall (0:ℂ) ‖x‖).norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (fun _ h => (hd.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (hs (hh h))))
      (fun z hz => second_bound hd hb (x := z) (by simpa using hh hz))
      (mem_closedBall_self (norm_nonneg _)) hy
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa using hy) (by positivity))
  have h := (convex_closedBall (0:ℂ) ‖x‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => f y - y * deriv f 0) (f' := fun y => deriv f y - deriv f 0)
    (fun y hy => by
      have hy' := hd.differentiableAt (isOpen_ball.mem_nhds (hs (hh hy)))
      simpa only [one_mul] using (hy'.hasDerivAt.fun_sub
        ((hasDerivAt_id' y).mul_const (deriv f 0))).hasDerivWithinAt)
    he (mem_closedBall_self (norm_nonneg _)) (show x ∈ closedBall (0:ℂ) ‖x‖ by simp)
  rw [sub_right_comm]
  simpa only [zero_mul,sub_zero,pow_two,mul_assoc] using h

lemma imaginary_cost (hd : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ M) (hr : ∀ t : ℝ, |t| < 1 → (f t).im = 0)
    {x : ℂ} (hx : ‖x‖ ≤ 1/4) (hi : x.re = 0) :
    |(f x).re-(f 0).re| ≤ 16*M*‖x‖^2 := by
  have h := (Complex.abs_re_le_norm _).trans (quadratic hd hb hx)
  have ht := derivative_real (hd.differentiableAt (ball_mem_nhds _ one_pos)) hr
  simpa only [Complex.sub_re,Complex.mul_re,hi,ht,zero_mul,mul_zero,sub_zero] using h

end Melting.Upper.Cauchy
