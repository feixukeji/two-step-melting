import Melting.Lattice
import Melting.Quadratic
import Melting.Window

/-! A consequence of the two-copy covariance for restrictions to a
subgroup. First test the signed density against additional Gaussian
factors on invariant rows. -/
noncomputable section
open MeasureTheory Real Orientation.Joint Finset Filter
namespace Melting.Upper
namespace Restrict

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] {Γ : AddSubgroup G} {f : G → ℝ}

/-- Nonnegative real part of the transform on gauge-invariant rows. -/
def Positive (μ : Measure G) (Γ : AddSubgroup G) (f : G → ℝ) :=
  ∀ L : G →+ ℝ, Measurable L → (∀ m ∈ Γ, L m = 0) →
    0 ≤ ∫ x, f x * cos (L x) ∂μ

omit [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] in
lemma trigonometric {L : G →+ ℝ} (hl : Measurable L) (hi : Integrable f μ) :
    Integrable (fun x => f x*cos (L x)) μ ∧ Integrable (fun x => f x*sin (L x)) μ := by
  constructor
  · refine hi.norm.mono' (hi.aestronglyMeasurable.mul hl.cos.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  · refine hi.norm.mono' (hi.aestronglyMeasurable.mul hl.sin.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul,Real.norm_eq_abs (sin _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)

lemma Positive.square (hp : Positive μ Γ f) (hi : Integrable f μ)
    {L : G →+ ℝ} (hm : Measurable L) (hg : ∀ m ∈ Γ, L m = 0) {a : ℝ} (ha : 0 < a) :
    Positive μ Γ (fun x => f x * exp (-a * (L x)^2)) := by
  intro K hK hk
  let b := 1/(4*a)
  have hb : 0 < b := by unfold b; positivity
  let Z := ∫ t : ℝ, exp (-b*t^2)
  have hz : 0 < Z := by unfold Z; rw [integral_gaussian]; positivity
  have he (x) : (∫ t, bell b 0 t * cos (t * L x)) = Z * exp (-a * (L x)^2) := by
    have hh := (bell_wave hb 0 (L x) 0).2
    rw [show -(L x ^ 2)/(4*b) = -a*L x^2 by unfold b; field_simp] at hh
    simpa [Z] using hh
  have hh := (mixture_integral (bell_integrable hb 0) hm (trigonometric hK hi).1 he).2
  simp_rw [mul_right_comm (f _) (exp _) (cos _)]
  apply nonneg_of_mul_nonneg_right _ hz
  rw [← hh]
  apply integral_nonneg
  intro t
  apply mul_nonneg (exp_nonneg _)
  have h₁ := hp (K+t • L) (hK.add (measurable_const.mul hm))
    (fun m h => by simp [hk m h,hg m h])
  have h₂ := hp (K-t • L) (hK.sub (measurable_const.mul hm))
    (fun m h => by simp [hk m h,hg m h])
  have h₃ := (trigonometric (L := K+t • L) (hK.add (measurable_const.mul hm)
    : Measurable (K+t • L)) hi).1
  have h₄ := (trigonometric (L := K-t • L) (hK.sub (measurable_const.mul hm)
    : Measurable (K-t • L)) hi).1
  have h := add_nonneg h₁ h₂
  rw [← integral_add h₃ h₄] at h
  have eq (x) : f x*cos ((K+t • L) x)+f x*cos ((K-t • L) x) =
      2*(f x*cos (K x)*cos (t*L x)) := by simp [cos_add,cos_sub]; ring
  simp_rw [eq,integral_const_mul] at h
  linarith

theorem Positive.squares_test (hp : Positive μ Γ f) (hi : Integrable f μ)
    {ι : Type} {L : ι → G →+ ℝ} (hl : Rows Γ L) {a : ℝ} (ha : 0 < a)
    (D : Finset ι) :
    Integrable (fun x => f x * exp (-a*squares D L x)) μ ∧
    0 ≤ ∫ x, f x * exp (-a*squares D L x) ∂μ := by
  classical
  suffices ∀ S : Finset ι, Integrable (fun x => f x * exp (-a*squares S L x)) μ ∧
      Positive μ Γ (fun x => f x * exp (-a*squares S L x)) by
    obtain ⟨hi',hh⟩ := this D
    exact ⟨hi',by simpa using hh 0 measurable_zero (by simp)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => simpa [squares] using And.intro hi hp
  | @insert i S hn ih =>
    have eq (x) : f x * exp (-a*squares (insert i S) L x) =
        f x * exp (-a*squares S L x) * exp (-a*L i x^2) := by
      rw [mul_assoc,← exp_add,squares,squares,sum_insert hn]
      congr 2; ring
    simp_rw [eq]
    refine ⟨?_,ih.2.square ih.1 (hl.meas i) (hl.zero i) ha⟩
    refine ih.1.norm.mono' (ih.1.aestronglyMeasurable.mul
      (measurable_const.mul ((hl.meas i).pow_const 2)).exp.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))

end Restrict
end Melting.Upper
