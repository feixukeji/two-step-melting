import Melting.Upper.Cauchy
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Derivatives in real directions of bounded analytic translates.
Taking one such derivative costs one unit of imaginary width. -/
noncomputable section
open Real Filter Metric Melting.Upper.Cauchy
open scoped Topology
namespace Melting.Fine.Scalar.Analytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Rule (E : Type) := E → E → ℂ
def line (f : Rule E) (v x y : E) (z : ℂ) := f (x+z.re • v) (y+z.im • v)
def D (f : Rule E) (v : E) : Rule E := fun x y => deriv (fun t : ℝ => f (x+t • v) y) 0

structure Tube (f : Rule E) (a M : ℝ) : Prop where
  nn : 0 ≤ M
  bound : ∀ x y, ‖y‖ ≤ a → ‖f x y‖ ≤ M
  holo : ∀ v x y, ‖v‖ ≤ 1 → ‖y‖+1 ≤ a → DifferentiableOn ℂ (line f v x y) (ball 0 1)

variable {a M : ℝ} {f : Rule E}

lemma imag_le {v y : E} (hv : ‖v‖ ≤ 1) (hy : ‖y‖+1 ≤ a) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) : ‖y+z.im • v‖ ≤ a := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply le_trans _ hy
  exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) hv).trans
    ((Complex.abs_im_le_norm _).trans (mem_ball_zero_iff.mp hz).le))

namespace Tube

lemma small_deriv (h : Tube f a M) {v : E} (hv : ‖v‖ ≤ 1) (x : E) {y : E}
    (hy : ‖y‖+1 ≤ a) :
    HasDerivAt (fun t : ℝ => f (x+t • v) y) (deriv (line f v x y) 0) 0 := by
  have hh := ((h.holo v x y hv hy).differentiableAt
    (ball_mem_nhds 0 one_pos)).hasDerivAt
  have ht : HasDerivAt (line f v x y) (deriv (line f v x y) 0) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact hh
  simpa [line] using ht.comp_ofReal

lemma hasD (h : Tube f a M) (v x : E) {y : E} (hy : ‖y‖+1 ≤ a) :
    HasDerivAt (fun t : ℝ => f (x+t • v) y) (D f v x y) 0 := by
  by_cases hn : v = 0
  · subst v; simp [D,hasDerivAt_const]
  have hv := norm_pos_iff.mpr hn
  have hh : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hv.ne']
  apply DifferentiableAt.hasDerivAt
  have hc := h.small_deriv hh x hy
  have hd : HasDerivAt (fun t : ℝ => f (x+t • (‖v‖⁻¹ • v)) y)
      (deriv (line f (‖v‖⁻¹ • v) x y) 0) (0*‖v‖) := by simpa
  have he := hd.scomp 0 ((hasDerivAt_id' (0:ℝ)).mul_const ‖v‖)
  simpa only [Function.comp_def,smul_smul,mul_inv_cancel_right₀ hv.ne'] using he.differentiableAt

lemma hom (h : Tube f a M) (v x : E) {y : E} (hy : ‖y‖+1 ≤ a) (c : ℝ) :
    D f (c • v) x y = c • D f v x y := by
  have ht : HasDerivAt (fun t : ℝ => f (x+t • v) y) (D f v x y) (0*c) := by
    rw [zero_mul]; exact h.hasD _ _ hy
  have he := ht.scomp 0 ((hasDerivAt_id' (0:ℝ)).mul_const c)
  exact (h.hasD (c • v) x hy).unique (by simpa only [one_mul,Function.comp_def,smul_smul] using he)

lemma D_bound (h : Tube f a M) (v x : E) {y : E} (hy : ‖y‖+1 ≤ a) :
    ‖D f v x y‖ ≤ 4*M*‖v‖ := by
  by_cases hn : v = 0
  · simp [hn,D]
  have hv := norm_pos_iff.mpr hn
  have hh : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hv.ne']
  have ht := cauchy_bound (h.holo _ x _ hh hy)
    (fun _ hz => h.bound _ _ (imag_le hh hy hz))
    (show ‖(0:ℂ)‖ ≤ 1/2 by norm_num)
  rw [← (h.small_deriv hh x hy).deriv] at ht
  change ‖D f (‖v‖⁻¹ • v) x y‖ ≤ _ at ht
  rw [h.hom _ _ hy,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hv] at ht
  rwa [mul_comm _ ‖v‖]

lemma taylor (h : Tube f a M) (v x : E) {y : E} (hy : ‖y‖+1 ≤ a) (s : ℝ) :
    ‖f (x+s • v) y - f x y - s • D f v x y‖ ≤ 48*M*‖v‖^2*s^2 := by
  have hm := h.nn
  by_cases hn : v = 0
  · simp [hn,D]
  have hv := norm_pos_iff.mpr hn
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ ≤ 1 := by
    rw [show u = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hv.ne']
  by_cases hs : |s| * ‖v‖ ≤ 1/4
  · let z : ℂ := ↑(s*‖v‖)
    have hz : ‖z‖ = |s| * ‖v‖ := by simp [z]
    have ht := quadratic (h.holo u x y hu hy) (fun _ hh => h.bound _ _ (imag_le hu hy hh))
      (hz.trans_le hs)
    have he : deriv (line f u x y) 0 = D f u x y := (h.small_deriv hu x hy).deriv.symm
    rw [he,hz,show line f u x y z = f (x+s • v) y by
      simp [line,u,z,smul_smul,mul_inv_cancel_right₀ hv.ne'],
      show line f u x y 0 = f x y by simp [line],
      show z * D f u x y = s • D f v x y by
        rw [show z = ((s*‖v‖:ℝ):ℂ) by rfl,← Complex.real_smul,h.hom _ _ hy,smul_smul,
          mul_inv_cancel_right₀ hv.ne'],mul_pow,sq_abs] at ht
    exact ht.trans (by linarith only [mul_nonneg hm (mul_nonneg (sq_nonneg s) (sq_nonneg ‖v‖))])
  have ht : ‖f (x+s • v) y - f x y‖ ≤ M + M :=
    (norm_sub_le _ _).trans (add_le_add (h.bound _ _ (by linarith)) (h.bound _ _ (by linarith)))
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  have hh : 2 + 4*(|s| * ‖v‖) ≤ 48*(|s| * ‖v‖)^2 := by nlinarith
  rw [mul_pow,sq_abs] at hh
  linarith only [ht,mul_le_mul_of_nonneg_left hh hm,
    mul_le_mul_of_nonneg_left (h.D_bound v x hy) (abs_nonneg s)]

lemma quotient (h : Tube f a M) (v x : E) {y : E} (hy : ‖y‖+1 ≤ a)
    {s : ℝ} (hs : 0 < s) :
    dist (s⁻¹ • (f (x+s • v) y - f x y)) (D f v x y) ≤ 48*M*‖v‖^2*s := by
  rw [dist_eq_norm_sub,← inv_smul_smul₀ hs.ne' (D f v x y),← smul_sub,
    norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hs]
  exact (h.taylor _ _ hy _).trans_eq (by ring)

lemma derive (h : Tube f a M) (v : E) : Tube (D f v) (a-1) (4*M*‖v‖) := by
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) h.nn) (norm_nonneg _),
    fun x y hy => h.D_bound _ _ (by linarith),?_⟩
  intro w x y hw hy
  let G := fun (s : ℝ) (z : ℂ) =>
    s⁻¹ • (line f w (x+s • v) y z - line f w x y z)
  have hh : TendstoUniformlyOn G (line (D f v) w x y) (𝓝[>] 0) (ball 0 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hl := hi.const_mul (48*M*‖v‖^2)
    rw [mul_zero] at hl
    filter_upwards [hl.eventually_lt_const hε,self_mem_nhdsWithin] with t ht ht' z hz
    have hq := h.quotient v (x+z.re • w) (y := y+z.im • w)
      (by linarith [imag_le hw hy hz]) (show 0 < t from ht')
    simpa only [G,line,add_right_comm x (t • v),dist_comm] using hq.trans_lt ht
  apply hh.tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
  filter_upwards with s
  have hr : ‖y‖+1 ≤ a := by linarith
  simp only [G,Complex.real_smul]
  exact (differentiableOn_const _).mul ((h.holo w (x+s • v) y hw hr).sub (h.holo w x y hw hr))

end Tube
end Melting.Fine.Scalar.Analytic
