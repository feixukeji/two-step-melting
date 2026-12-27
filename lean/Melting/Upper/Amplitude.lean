import Melting.Upper.ComplexVariance
import Melting.Upper.HolomorphicIntegral

/-! Gaussian integral representation of the complex amplitude. No choice of
a square-root branch or separate determinant computation is required. -/
noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Upper

def kernelC (p : T → ℝ) (d w : CV) (k : V) := Complex.exp (-varC p d w k)
def ampC (p : T → ℝ) (d w : CV) := (∫ k, kernelC p d w k) / (2*(π:ℂ))^2
def ampCost (m D : ℝ) :=
  varCost D * loss (rate m/2) 1 * (∫ k, gauss (rate m/2/2) k) / (2*π)^2

structure Good (m D : ℝ) (d w : CV) : Prop where
  target : ‖d‖ ≤ 1
  tilt : ‖w‖ ≤ 1
  mass : momentBound D * ‖w‖^2 ≤ 1/2
  variance : varCost D * (‖w‖ + ‖d‖) ≤ rate m / 2

variable {p : T → ℝ} {z : T} {m D : ℝ} {d w : CV}

lemma varCost_pos (D : ℝ) : 0 < varCost D := by
  have h : 0 < momentBound D := massBound_pos _
  unfold varCost; positivity

lemma kernelC_measurable (p : T → ℝ) (d w : CV) : Measurable (kernelC p d w) := by
  have hv : Measurable (varNum p d w) := by
    exact Measurable.tsum (fun i => by unfold varTerm dot pair; fun_prop)
  unfold kernelC varC
  fun_prop

lemma Envelope.kernel_bound (H : Envelope p z m D) (hg : Good m D d w) (k : V) :
    ‖kernelC p d w k‖ ≤ gauss (rate m/2) k := by
  have h := (Complex.abs_re_le_norm _).trans (H.var_close hg.target hg.tilt hg.mass k)
  rw [Complex.sub_re,Complex.ofReal_re] at h
  rw [kernelC,Complex.norm_exp,Complex.neg_re,gauss,exp_le_exp]
  linarith only [(abs_le.mp h).1,H.centered.lower k,
    mul_le_mul_of_nonneg_right hg.variance (sq_nonneg ‖k‖)]

lemma Envelope.kernel_diff (H : Envelope p z m D) (hg : Good m D d w) (k : V) :
    ‖kernelC p d w k - (leading (halfVar p (disp (bary p))) k:ℂ)‖ ≤
      (varCost D * loss (rate m/2) 1 * (‖w‖+‖d‖)) * gauss (rate m/2/2) k := by
  let Q := halfVar p (disp (bary p)) k
  let x := (Q:ℂ) - varC p d w k
  let c := rate m / 2
  have hc : 0 < c := half_pos (rate_pos H.pos)
  have hq : rate m * ‖k‖^2 ≤ Q := H.centered.lower k
  have hx : ‖x‖ ≤ varCost D * (‖w‖+‖d‖)*‖k‖^2 := by
    rw [show x = _ from rfl,norm_sub_rev]
    exact H.var_close hg.target hg.tilt hg.mass k
  have h1 := hx.trans (mul_le_mul_of_nonneg_right hg.variance (sq_nonneg ‖k‖))
  have he : ‖Complex.exp x - 1‖ ≤ ‖x‖ * exp ‖x‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp x 1
  have he' : exp ‖x‖ * exp (-Q) ≤ exp (-c * ‖k‖^2) := by
    rw [← exp_add,exp_le_exp]
    unfold c
    linarith
  have eq : kernelC p d w k - (leading (halfVar p (disp (bary p))) k:ℂ) =
      (Complex.exp x - 1)*Complex.exp (-(Q:ℂ)) := by
    rw [kernelC,leading,Complex.ofReal_exp,Complex.ofReal_neg,sub_mul,one_mul,← Complex.exp_add]
    unfold x Q
    ring_nf
  rw [eq,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
  apply (mul_le_mul_of_nonneg_right he (exp_nonneg _)).trans
  rw [mul_assoc]
  apply (mul_le_mul hx he' (by positivity)
    (by have := varCost_pos D; positivity)).trans
  have ha := absorb hc (sq_nonneg ‖k‖) 1
  rw [pow_one] at ha
  have ht := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ varCost D * (‖w‖+‖d‖) by have := varCost_pos D; positivity)
  unfold gauss
  unfold c at *
  linarith only [ht]

theorem Envelope.amp_close (H : Envelope p z m D) (hg : Good m D d w) :
    ‖ampC p d w - (prefactor p (bary p):ℂ)‖ ≤ ampCost m D * (‖w‖+‖d‖) := by
  have hc := half_pos (rate_pos H.pos)
  have hi := (gauss_integrable hc).mono' (kernelC_measurable p d w).aestronglyMeasurable
    (Filter.Eventually.of_forall (H.kernel_bound hg))
  have hi' : Integrable (fun k => (leading (halfVar p (disp (bary p))) k:ℂ)) :=
    H.centered.fourier.int_leading.ofReal
  have ht := norm_integral_le_of_norm_le
    ((gauss_integrable (half_pos hc)).const_mul _) (Filter.Eventually.of_forall (H.kernel_diff hg))
  rw [integral_sub hi hi',integral_const_mul,integral_complex_ofReal] at ht
  rw [ampC,prefactor,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,
    Complex.ofReal_ofNat,← sub_div,norm_div,norm_pow,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos pi_pos]
  apply (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans
  exact le_of_eq (by unfold ampCost; ring)

variable {s : Set ℂ} {a b : ℂ → CV}

lemma Envelope.varNum_holo (H : Envelope p z m D) (hs : IsOpen s)
    (ha : DifferentiableOn ℂ a s) (hb : DifferentiableOn ℂ b s)
    (hg : ∀ t ∈ s, Good m D (a t) (b t)) (k : V) :
    DifferentiableOn ℂ (fun t => varNum p (a t) (b t) k) s := by
  let c := 4*(1+1)*‖k‖^2
  have ht : (fun t => varNum p (a t) (b t) k) =
      fun t => ∑' i, varTerm p (a t) (b t) k (i+z) := by
    funext t
    exact ((Equiv.addRight z).tsum_eq (varTerm p (a t) (b t) k)).symm
  have hu := ((Equiv.addRight z).summable_iff.mpr (H.var_zero k).summable).norm
  rw [ht]
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i t => varTerm p (a t) (b t) k (i+z))
    (((massBound_sum (D+8*massBound D)).mul_right c).summable.add hu) ?_ hs ?_
  · intro i
    unfold varTerm mgfTerm pair
    fun_prop
  · intro i t h
    have hd := (hg t h).target
    have hw := (hg t h).tilt
    apply (norm_le_norm_sub_add _ (varTerm p 0 0 k (i+z))).trans
    apply add_le_add _ le_rfl
    apply (H.var_diff hd hw k i).trans
    unfold c
    gcongr

theorem Envelope.amp_holo (H : Envelope p z m D) (hs : IsOpen s)
    (ha : DifferentiableOn ℂ a s) (hb : DifferentiableOn ℂ b s)
    (hg : ∀ t ∈ s, Good m D (a t) (b t)) :
    DifferentiableOn ℂ (fun t => ampC p (a t) (b t)) s := by
  have hm := H.mgf_holo hs hb (fun t h => (hg t h).tilt)
  have hn (t : ℂ) (h : t ∈ s) : mgf p (b t) ≠ 0 := by
    exact norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le
      (H.mgf_lower (hg t h).tilt (hg t h).mass))
  have hd (k : V) : DifferentiableOn ℂ (fun t => kernelC p (a t) (b t) k) s :=
    ((H.varNum_holo hs ha hb hg k).div hm hn).neg.cexp
  exact (integral_holo (F := fun t => kernelC p (a t) (b t)) hs
    (fun t => (kernelC_measurable _ _ _).aestronglyMeasurable) hd
    (gauss_integrable (half_pos (rate_pos H.pos))) (fun t h => H.kernel_bound (hg t h))).div_const _

end Melting.Upper
