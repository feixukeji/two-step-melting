import Melting.Moment
import Melting.PathLower
import Orientation.Response
import Melting.StatementFine
import Mathlib.Analysis.Calculus.DerivativeTest

/-! The unstrained partition function dominates each strained one by
positive definiteness. The free energy thus has a nonnegative Hessian. -/
noncomputable section
open Orientation Real MeasureTheory Filter
open scoped Topology ENNReal
namespace Melting.Fine.Strain
variable {Λ : Region} {w β : ℝ}

lemma density_eq (hw : 0 < w) (F : Orientation.Strain) (s : ℝ) (z : Sample Λ) :
    density Λ (quadratic w) β F s 0 z =
      exp (-(β/2 * (∑ e ∈ edges Λ, (P (sampleB z) e + s*strain F e)^2) +
        β*w * ∑ f ∈ faces Λ, Orientation.sq (curl (sampleB z) f))) := by
  have hp (t) : quadratic w t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc : cores Λ (quadratic w) (fill Λ 0 z) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => hp _
  rw [density,Orientation.weight,ite_eq_right hc,cores,ENNReal.toReal_sum (fun _ _ => hp _)]
  simp only [quadratic,ENNReal.toReal_ofReal (mul_nonneg hw.le (sq_nonneg' _))]
  simp only [Orientation.elastic,
    sampleB,curl_B,Orientation.sq,dot,Prod.fst_neg,Prod.snd_neg,neg_mul_neg,← Finset.mul_sum]
  congr 1; ring

lemma density_norm (hw : 0 < w) (hb : 0 < β) (F : Orientation.Strain) (s : ℝ) :
    ∃ v : EuclideanSpace ℝ (ElasticIndex Λ), ∀ z : Sample Λ,
      density Λ (quadratic w) β F s 0 z =
        exp (-‖elasticRows Λ w β (sampleB z) + v‖^2) ∧
      density Λ (quadratic w) β F (-s) 0 z =
        exp (-‖elasticRows Λ w β (sampleB z) - v‖^2) := by
  let t := fun s : ℝ => (WithLp.toLp 2 (Sum.elim
    (fun e : ↥(edges Λ) => √(β/2)*(s*strain F e)) (fun _ => 0)) :
    EuclideanSpace ℝ (ElasticIndex Λ))
  have he (u : ℝ) (z : Sample Λ) :
      density Λ (quadratic w) β F u 0 z =
        exp (-‖elasticRows Λ w β (sampleB z) + t u‖^2) := by
    rw [density_eq hw,EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [t,elasticRows,LinearMap.coe_mk,AddHom.coe_mk,PiLp.add_apply,
      Sum.elim_inl,Sum.elim_inr,add_zero,← mul_add,mul_pow,
      sq_sqrt (by positivity : 0 ≤ β/2),sq_sqrt (by positivity : 0 ≤ β*w)]
    rw [← Finset.sum_add_distrib,← Finset.sum_attach (edges Λ),← Finset.sum_attach (faces Λ)]
    simp only [Finset.univ_eq_attach,Finset.mul_sum,Orientation.sq,dot,pow_two,mul_add]
  have ht : t (-s) = -t s := by
    ext i; cases i <;> simp [t]
  refine ⟨t s,fun z => ⟨he _ _,?_⟩⟩
  rw [he,ht,sub_eq_add_neg]

theorem mass_even (hw : 0 < w) (hb : 0 < β) (Λ : Region) (F : Orientation.Strain) (s : ℝ) :
    mass Λ (quadratic w) β F (-s) 0 = mass Λ (quadratic w) β F s 0 := by
  obtain ⟨v,hv⟩ := density_norm (Λ := Λ) hw hb F s
  unfold mass
  rw [← gauge_inversion _ (gauge_density _ _ _ s)]
  apply integral_congr_ae
  filter_upwards with z
  rw [(hv z).2,(hv (-z)).1,show sampleB (-z) = -sampleB z from funext (B_inv z),
    map_neg,show ∀ x y : EuclideanSpace ℝ (ElasticIndex Λ), -x+y = -(x-y)
      from fun x y => by abel,norm_neg]

theorem mass_le (hw : 0 < w) (hb : 0 < β) (Λ : Region) (F : Orientation.Strain) (s : ℝ) :
    mass Λ (quadratic w) β F s 0 ≤ mass Λ (quadratic w) β F 0 0 := by
  let f := fun t => density Λ (quadratic w) β F t 0
  have hi (t) : Integrable (f t) (reference Λ) :=
    integrable_density Λ F t 0 (admissible_quadratic hw) hb
  have hm (t) : Measurable (f t) := measurable_density Λ F t 0 _ _
  obtain ⟨v,hv⟩ := density_norm (Λ := Λ) hw hb F s
  let X := fun z : Sample Λ => elasticRows Λ w β (sampleB z)
  have h₀ (z) : f 0 z = exp (-‖X z‖^2) := by
    rw [show exp (-‖X z‖^2) = _ from (density_zero hw hb z).symm]
    simp [f,density,Orientation.weight,Orientation.elastic]
  have he (z) : f s z = exp (-‖X z+v‖^2) := (hv z).1
  have hf (z) : f (-s) z = exp (-‖X z-v‖^2) := (hv z).2
  have hp : 0 ≤ ∫ z, 2*f 0 z - f (-s) z - f s z ∂reference Λ := by
    apply Orientation.Joint.positive_integral
    · exact ((measurable_const.mul (hm 0)).sub (hm _)).sub (hm _)
    · exact (((hi 0).const_mul 2).sub (hi _)).sub (hi _)
    · intro m z; simp [f,gauge_density]
    · intro z
      have hz : X (-z) = -X z := by
        unfold X; rw [show sampleB (-z) = -sampleB z from funext (B_inv z),map_neg]
      rw [h₀,h₀,he,he,hf,hf,hz,show -X z-v = -(X z+v) by abel,
        show -X z+v = -(X z-v) by abel,norm_neg,norm_neg,norm_neg]
      ring
    · intro n z
      have hx (i j) : X (z i-z j) = X (z i) - X (z j) := by
        unfold X; rw [sampleB_sub,map_sub]
      simp only [h₀,he,hf,hx]
      exact gaussian_difference (fun i => X (z i)) v
  have hi' : Integrable (fun z => 2*f 0 z - f (-s) z) (reference Λ) :=
    ((hi 0).const_mul 2).sub (hi _)
  rw [integral_sub hi' (hi s),
    integral_sub ((hi 0).const_mul 2) (hi (-s)),integral_const_mul] at hp
  change 0 ≤ 2*mass Λ (quadratic w) β F 0 0 - mass Λ (quadratic w) β F (-s) 0 -
    mass Λ (quadratic w) β F s 0 at hp
  rw [mass_even hw hb] at hp
  linarith

lemma second_min {f : ℝ → ℝ} (hc : Continuous f) (hm : IsLocalMin f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! hn
  have hh := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hc.continuousAt
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm,hh] with x hx hy
    exact le_antisymm hy hx
  have hd := he.deriv.deriv.eq_of_nhds
  simp at hd
  exact hn.ne hd

end Melting.Fine.Strain
