import Melting.Upper.CauchyLine
import Melting.Upper.Smoothed

/-! Quadratic real changes of the inverse tilt and of the amplitude on
the imaginary axis. -/
noncomputable section
open Orientation Real Metric
namespace Melting.Upper

lemma scalar_imaginary {r M : ℝ} (hr : 0 < r) (hm : 0 ≤ M) (F : CV → ℂ)
    (hd : ∀ w : V, ‖w‖ ≤ r → DifferentiableOn ℂ (fun z : ℂ => F (z • liftR w)) (ball 0 1))
    (hb : ∀ w, ‖w‖ ≤ r → ‖F w‖ ≤ M*‖w‖)
    (ht : ∀ w : V, ‖w‖ ≤ r → (F (liftR w)).im = 0)
    {v : V} (hv : ‖v‖ ≤ r/4) :
    |(F (Complex.I • liftR v)).re| ≤ (16*M/r) * ‖v‖^2 := by
  have h₀ : F 0 = 0 := norm_le_zero_iff.mp (by simpa using hb 0 (by simpa using hr.le))
  by_cases h : v = 0
  · simp [h,h₀]
  have hn := norm_pos_iff.mpr h
  let w := (r/‖v‖) • v
  have hw : ‖w‖ = r := by
    rw [show w = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r/‖v‖),
      div_mul_cancel₀ _ hn.ne']
  let a := Complex.I * ((‖v‖/r:ℝ):ℂ)
  have ha : ‖a‖ = ‖v‖/r := by simp [a,abs_of_pos hr]
  have he : a • liftR w = Complex.I • liftR v := by
    have he' : liftR w = ((r/‖v‖:ℝ):ℂ) • liftR v := by
      ext <;> simp [w,liftR]
    rw [he',smul_smul]
    congr 1
    unfold a
    push_cast
    have hv' : (‖v‖:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  have hb' (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      ‖F (z • liftR w)‖ ≤ M*r := by
    have ht : ‖z • liftR w‖ ≤ r := by
      rw [norm_smul,norm_liftR,hw]
      exact mul_le_of_le_one_left hr.le (by simpa using (mem_ball.mp hz).le)
    exact (hb _ ht).trans (mul_le_mul_of_nonneg_left ht hm)
  have ht' (t : ℝ) (ht₀ : |t| < 1) : (F ((t:ℂ) • liftR w)).im = 0 := by
    rw [show (t:ℂ) • liftR w = liftR (t • w) by ext <;> simp [liftR]]
    apply ht
    rw [norm_smul,hw,Real.norm_eq_abs]
    exact mul_le_of_le_one_left hr.le ht₀.le
  have hh := Cauchy.imaginary_cost (hd w hw.le) hb' ht'
    (x := a) (by rw [ha,div_le_iff₀ hr]; linarith) (by simp [a])
  rw [he,zero_smul,h₀,Complex.zero_re,sub_zero,ha] at hh
  apply hh.trans
  exact le_of_eq (by field_simp)

def tiltSecond (K : ℝ) := 16*tiltCost K/chartRadius K
def ampSecond (K : ℝ) := 2*(16*chartCost K/chartRadius K)+chartCost K^2

variable {κ K : ℝ} {g : V} (c : Chart κ K g)

lemma Chart.tilt_cost {v : V} (hv : ‖v‖ ≤ chartRadius K/4) :
    ‖realPart (c.h (Complex.I • liftR v)) - g‖ ≤ tiltSecond K * ‖v‖^2 := by
  have hp := chart_pos K
  have hs (w : V) (hw : ‖w‖ ≤ chartRadius K) :
      DifferentiableOn ℂ (fun z : ℂ => c.h (z • liftR w) - liftR g) (ball 0 1) := by
    have h := (c.holo (ball 0 1) isOpen_ball (fun z => z • liftR w) (by fun_prop)
      (fun z hz => by
        rw [norm_smul,norm_liftR]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using (mem_ball.mp hz).le)).trans hw)).1
    exact h.sub (differentiableOn_const _)
  have he (w : V) (hw : ‖w‖ ≤ chartRadius K) : ∃ a, c.h (liftR w) = liftR a := by
    obtain ⟨a,h,_⟩ := c.real w hw; exact ⟨a,h⟩
  rw [Prod.norm_def,max_le_iff]
  constructor
  · have h := scalar_imaginary hp (tilt_pos K).le (fun w => (c.h w-liftR g).1)
      (fun w h => (hs w h).fst) (fun w h => (norm_fst_le _).trans (c.bound w h))
      (fun w h => by obtain ⟨a,ha⟩ := he w h; simp only [ha]; simp [liftR]) hv
    simpa [realPart,liftR,tiltSecond] using h
  · have h := scalar_imaginary hp (tilt_pos K).le (fun w => (c.h w-liftR g).2)
      (fun w h => (hs w h).snd) (fun w h => (norm_snd_le _).trans (c.bound w h))
      (fun w h => by obtain ⟨a,ha⟩ := he w h; simp only [ha]; simp [liftR]) hv
    simpa [realPart,liftR,tiltSecond] using h

lemma Chart.amp_cost {v : V} (hv : ‖v‖ ≤ chartRadius K/4) :
    ‖c.a (Complex.I • liftR v)/(amp κ g:ℂ)‖ ≤ exp (ampSecond K*‖v‖^2) := by
  have hp := chart_pos K
  have hm := chartCost_nonneg K
  let F := fun z => c.a z / (amp κ g:ℂ) - 1
  have hd (w : V) (hw : ‖w‖ ≤ chartRadius K) :
      DifferentiableOn ℂ (fun z : ℂ => F (z • liftR w)) (ball 0 1) := by
    have h := (c.holo (ball 0 1) isOpen_ball (fun z => z • liftR w) (by fun_prop)
      (fun z hz => by
        rw [norm_smul,norm_liftR]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using (mem_ball.mp hz).le)).trans hw)).2.2
    exact (h.div_const _).sub (differentiableOn_const _)
  have ht (w : V) (hw : ‖w‖ ≤ chartRadius K) : (F (liftR w)).im = 0 := by
    obtain ⟨a,_,_,_,ha⟩ := c.real w hw
    simp only [F,ha,← Complex.ofReal_div,Complex.sub_im,Complex.ofReal_im,Complex.one_im,sub_zero]
  let z := F (Complex.I • liftR v)
  have hx : |z.re| ≤ _ := scalar_imaginary hp hm F hd c.amplitude ht hv
  have hn : ‖z‖ ≤ chartCost K*‖v‖ := by
    simpa only [norm_smul,Complex.norm_I,one_mul,norm_liftR] using
      c.amplitude (Complex.I • liftR v) (by rw [norm_smul,Complex.norm_I,one_mul,norm_liftR]; linarith)
  have h₁ : 0 ≤ ampSecond K*‖v‖^2 := by unfold ampSecond; positivity
  rw [show c.a (Complex.I • liftR v)/(amp κ g:ℂ) = z+1 from (sub_add_cancel _ _).symm]
  apply le_trans _ (add_one_le_exp _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have he : ‖z+1‖^2 = 1+2*z.re+‖z‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]; ring
  rw [he]
  have h₂ := sq_nonneg (ampSecond K*‖v‖^2)
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) hn 2
  unfold ampSecond at *
  linarith only [h₁,h₂,h₃,(le_abs_self _).trans hx]

end Melting.Upper
