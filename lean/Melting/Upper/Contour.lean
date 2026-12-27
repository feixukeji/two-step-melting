import Melting.Upper.HolomorphicIntegral
import Melting.Upper.Angular
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Contour shifting for the truncated numerator of §4.5.
Integrate the analytic translate on a disk first. Real translation
invariance and the identity theorem then give the shift directly. -/
noncomputable section
open Real MeasureTheory Filter Metric
open scoped Topology
namespace Melting.Upper

variable {E : Type} [MeasurableSpace E] {μ : Measure E}

def disk := ball (0:ℂ) 2
lemma zero_disk : (0:ℂ) ∈ disk := mem_ball_self (by norm_num)
lemma I_disk : Complex.I ∈ disk := by simp [disk]

structure Translate (μ : Measure E) (F : ℂ → E → ℂ) : Prop where
  meas : ∀ z ∈ disk, AEStronglyMeasurable (F z) μ
  holo : ∀ y, DifferentiableOn ℂ (fun z => F z y) disk
  dom : ∃ B : E → ℝ, Integrable B μ ∧ ∀ z ∈ disk, ∀ y, ‖F z y‖ ≤ B y
  real : ∀ r : ℝ, (r:ℂ) ∈ disk → (∫ y, F r y ∂μ) = ∫ y, F 0 y ∂μ

lemma Translate.by_shift [AddGroup E] [MeasurableAdd E] [μ.IsAddLeftInvariant]
    {F : ℂ → E → ℂ} (h : ∀ r : ℝ, (r:ℂ) ∈ disk → ∃ v, ∀ y, F r y = F 0 (v+y)) :
    ∀ r : ℝ, (r:ℂ) ∈ disk → (∫ y, F r y ∂μ) = ∫ y, F 0 y ∂μ := by
  intro r hr
  obtain ⟨v,hv⟩ := h r hr
  simp_rw [hv]
  exact integral_add_left_eq_self _ v

variable {F : ℂ → E → ℂ}

lemma Translate.integrable (h : Translate μ F) {z} (hz : z ∈ disk) : Integrable (F z) μ := by
  obtain ⟨B,hb,hu⟩ := h.dom
  exact hb.mono' (h.meas z hz) (Eventually.of_forall (hu z hz))

theorem Translate.shift (h : Translate μ F) :
    (∫ y, F 0 y ∂μ) = ∫ y, F Complex.I y ∂μ := by
  classical
  obtain ⟨B,hb,hu⟩ := h.dom
  let G := fun z => if z ∈ disk then F z else 0
  have he (z : ℂ) (hz : z ∈ disk) : G z = F z := ite_eq_left hz
  have hm (z : ℂ) : AEStronglyMeasurable (G z) μ := by
    unfold G
    split
    next hz => exact h.meas z hz
    exact aestronglyMeasurable_zero
  have ho : IsOpen disk := isOpen_ball
  have hd := integral_holo (F := G) ho hm
    (fun y => (h.holo y).congr (fun z hz => by simp only [he z hz])) hb
    (fun z hz => by rw [he z hz]; exact hu z hz)
  let a := ∫ y, F 0 y ∂μ
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr hx
  have hh : ∃ᶠ z in 𝓝[≠] (0:ℂ), (∫ y, G z y ∂μ) = a := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually (show ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ disk from
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds zero_disk))] with r hr
    rw [he _ hr,h.real r hr]
  have h' := (hd.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    ((differentiableOn_const a).analyticOnNhd ho) (convex_ball _ _).isPreconnected
      zero_disk hh I_disk
  simpa only [a,he _ I_disk] using h'.symm

/-- Absolute errors are paid against the original positive denominator.
ε controls the discarded lists and D the cost of the shift. -/
theorem Translate.estimate (h : Translate μ F) {f : E → ℂ} {w : E → ℝ} {ε D : ℝ}
    (hi : Integrable f μ) (hw : Integrable w μ) (hp : 0 < ∫ y, w y ∂μ)
    (hε : ∀ y, ‖f y-F 0 y‖ ≤ ε*w y)
    (hD : ∀ y, ‖F Complex.I y‖ ≤ exp D*w y) :
    ‖∫ y, f y ∂μ‖ / (∫ y, w y ∂μ) ≤ ε + exp D := by
  have he := norm_integral_le_of_norm_le (hw.const_mul _) (Eventually.of_forall hε)
  rw [integral_sub hi (h.integrable zero_disk),integral_const_mul,h.shift] at he
  have hs := norm_integral_le_of_norm_le (hw.const_mul _) (Eventually.of_forall hD)
  rw [integral_const_mul] at hs
  rw [div_le_iff₀ hp,add_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he hs)

/-- Exact modulus of the shifted Gaussian with a linear insertion.
q is its real cost, b the bilinear cross term, d the cost of the shift. -/
lemma gaussian_shift_norm (q b d g a : ℝ) :
    ‖Complex.exp (-((q:ℂ) + Complex.I*b + Complex.I^2*d) +
      Complex.I*((g:ℂ) + Complex.I*a))‖ = exp (-q)*exp (d-a) := by
  rw [Complex.norm_exp,← exp_add,Complex.I_sq]
  congr 1
  simp
  ring

lemma gaussian_domination (q b d g a : ℝ) (hd : 0 ≤ d) (hb : b^2 ≤ 4*q*d)
    (hq : 0 ≤ q) {z : ℂ} (hz : z ∈ disk) :
    ‖Complex.exp (-((q:ℂ) + z*b + z^2*d) + Complex.I*((g:ℂ) + z*a))‖ ≤
      exp (12*d+2*|a|)*exp (-q/2) := by
  have hn : ‖z‖ < 2 := by simpa [disk] using hz
  have hr := (Complex.abs_re_le_norm z).trans hn.le
  have hi := (Complex.abs_im_le_norm z).trans hn.le
  have h1 : -z.re*b ≤ 2*|b| := by
    rw [neg_mul]
    exact (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
  have h2 : -z.im*a ≤ 2*|a| := by
    rw [neg_mul]
    exact (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
  have h3 : 2*|b| ≤ q/2 + 8*d := by
    have hh : |b|^2 ≤ 4*q*d := by rwa [sq_abs]
    nlinarith [sq_nonneg (q/2-8*d),abs_nonneg b]
  have h4 : z.im^2 ≤ 4 := by linarith only [pow_le_pow_left₀ (abs_nonneg _) hi 2,sq_abs z.im]
  rw [Complex.norm_exp,← exp_add,exp_le_exp]
  simp only [pow_two,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right h4 hd,mul_nonneg (sq_nonneg z.re) hd]

end Melting.Upper
