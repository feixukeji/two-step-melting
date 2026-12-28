import Melting.Fine.Kernel

/-! Comparison with the unrestricted real Gaussian, in the normalization
where the quadratic form is the whole negative logarithm of the weight. -/
noncomputable section
open Orientation MeasureTheory Real Finset
open Melting.Upper.Block
namespace Melting.Fine

variable {w β M : ℝ} {Λ : Region}

def FormBound (w β : ℝ) (Λ : Region) (F : BondArray Λ →ₗ[ℝ] ℝ) (M : ℝ) : Prop :=
  ∀ X, F X ^ 2 ≤ M * ‖elasticRows Λ w β (extendB Λ X)‖^2

theorem free_cos (hw : 0 < w) (hb : 0 < β) (g : State → ℝ)
    (hg : Controlled Λ g) (F : BondArray Λ →ₗ[ℝ] ℝ)
    (he : ∀ z, F (bondsAt Λ z) = g (state Λ z)) (hM : 0 ≤ M) (h : FormBound w β Λ F M)
    (r : ℝ) : exp (-(M/4)*r^2) ≤ avg Λ w β (fun z => cos (r*g z)) := by
  let d := exp (-(M/4)*r^2)
  let D := law Λ w β
  let f := fun z : Sample Λ => r * g (state Λ z)
  have hq := admissible_quadratic hw
  have hi : Integrable (fun z => D z * cos (f z)) (reference Λ) := hg.cosine hq hb r
  have hd : Integrable D (reference Λ) := integrable_density Λ 0 0 0 hq hb
  have hi' : Integrable (fun z => D z * (cos (f z) - d)) (reference Λ) := by
    simp_rw [mul_sub]; exact hi.sub (hd.mul_const d)
  have he' (z) : f z = r * F (bondsAt Λ z) := by rw [he]
  have hh : 0 ≤ ∫ z, D z * (cos (f z) - d) ∂reference Λ := by
    apply Orientation.Joint.positive_integral
    · exact (measurable_density Λ 0 0 0 _ _).mul
        ((measurable_const.mul hg.meas).cos.sub measurable_const)
    · exact hi'
    · intro m z
      have hz := (bonds_readable Λ).1 _ (show gauge Λ m ∈ (gauge Λ).range from ⟨m,rfl⟩)
      simp only [D,law,gauge_density,he',map_add,hz,zero_add]
    · intro z
      simp only [D,law,density_inv hq,he',map_neg,mul_neg,cos_neg]
    · intro n z
      let A := (elasticRows Λ w β).comp (extendB Λ)
      have ht : ∀ X, (r • F) X ^ 2 ≤ r^2*M * ‖A X‖^2 := by
        intro X
        rw [LinearMap.smul_apply,smul_eq_mul,mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left (h X) (sq_nonneg _)
      have ha (p) : D p = exp (-‖A (bondsAt Λ p)‖^2) := by
        rw [show D p = _ from density_zero hw hb p]; simp [A,extendB_bonds]
      have hd' : d = exp (-(r^2*M/4)) := by unfold d; congr 1; ring
      simp_rw [ha,he',hd',map_sub (bondsAt Λ)]
      exact gaussian_test A (r • F) (by positivity) ht (fun i => bondsAt Λ (z i))
  simp_rw [mul_sub] at hh
  rw [integral_sub hi (hd.mul_const d),integral_mul_const] at hh
  change d ≤ (∫ z, D z * cos (f z) ∂reference Λ) / mass Λ (quadratic w) β 0 0 0
  rw [le_div_iff₀ (mass_pos Λ 0 0 0 hq hb (vacuum_allowed hq)),mul_comm]
  exact sub_nonneg.mp hh

theorem moment_le (hw : 0 < w) (hb : 0 < β) (h : Face → V)
    (hM : 0 ≤ M) (hf : FormBound w β Λ (chargeRow Λ h) M) :
    moment Λ w β h ≤ M / 2 := by
  rw [show M/2 = 2*(M/4) by ring]
  exact variance_of_cosine (admissible_quadratic hw) hb (Controlled.face _ _) _
    (free_cos hw hb _ (Controlled.face _ _) _ (chargeRow_eq h) hM hf)

theorem face_le (hw : 0 < w) (hb : 0 < β) (Λ : Region) (h : Face → V) :
    moment Λ w β h ≤ (∑ f ∈ faces Λ, Orientation.sq (h f)) / (β*w) / 2 := by
  have hp := sum_nonneg (s := faces Λ) (fun f _ => sq_nonneg' (h f))
  apply moment_le hw hb h (by positivity)
  intro X
  let Y := extendB Λ X
  have hc : (chargeRow Λ h X)^2 ≤ (∑ f ∈ faces Λ, Orientation.sq (h f)) *
      ∑ f ∈ faces Λ, Orientation.sq (curl Y f) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      (r := fun f => dot (h f) (-(curl Y f))) _ (fun _ _ => sq_nonneg' _)
      (fun _ _ => sq_nonneg' _)
    intro f _
    simpa [Orientation.sq,dot] using sq_dot_le (h f) (-curl Y f)
  apply hc.trans
  rw [elastic_norm _ hw hb,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [mul_comm _ (β*w)]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))

theorem power_le (hw : 0 < w) (hb : 0 < β) (k : V) (ξ : Pol) (Λ : Region) :
    power w β k ξ Λ ≤ (faces Λ).card * (∑ i, ‖ξ i‖^2) / (β*w) / 2 := by
  rw [power,avg,gibbs_amp _ _ _ (admissible_quadratic hw) hb]
  apply (add_le_add (face_le hw hb Λ (polField k ξ Complex.re))
    (face_le hw hb Λ (polField k ξ Complex.im))).trans_eq
  have he (f : Face) : Orientation.sq (polField k ξ Complex.re f) +
      Orientation.sq (polField k ξ Complex.im f) = ∑ i, ‖ξ i‖^2 := by
    have hh (i : Axis) : ‖ξ i‖^2 = (star (ξ i) * Orientation.wave k f).re^2 +
        (star (ξ i) * Orientation.wave k f).im^2 := by
      rw [← complex_sq,norm_mul,norm_star,Orientation.wave,Upper.phase_norm,mul_one]
    rw [Fin.sum_univ_two,hh,hh]
    unfold Orientation.sq dot polField
    dsimp; ring
  rw [← add_div,← add_div,← sum_add_distrib]
  simp_rw [he,sum_const,nsmul_eq_mul]

lemma power_nonneg (hw : 0 < w) (hb : 0 < β) (k : V) (ξ : Pol) (Λ : Region) :
    0 ≤ power w β k ξ Λ := by
  exact div_nonneg (integral_nonneg fun _ => mul_nonneg
    (density_nonneg Λ 0 0 0 (quadratic w) β _) (sq_nonneg _))
    (mass_pos Λ 0 0 0 (admissible_quadratic hw) hb
      (vacuum_allowed (admissible_quadratic hw))).le

end Melting.Fine
