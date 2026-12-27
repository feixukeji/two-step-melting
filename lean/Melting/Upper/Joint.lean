import Melting.Upper.CoarseMass

/-! Gaussian smoothing in the reference measure. The charge restriction
is left inside the integrals throughout. -/
noncomputable section
open Orientation MeasureTheory Real Finset
namespace Melting.Upper.Gaussian

variable {Λ : Region} {κ t : ℝ} {n : ℕ}

def joint (κ t : ℝ) (n : ℕ) (Z : BondArray Λ) (p : Sample Λ) :=
  exp (-prior t Z) * exp (-penalty t (field p) (D Z)) * facesWeight κ n p

lemma joint_nonneg (hk : 1 ≤ κ) (t : ℝ) (n : ℕ) (Z : BondArray Λ) (p : Sample Λ) :
    0 ≤ joint κ t n Z p :=
  mul_nonneg (mul_nonneg (exp_nonneg _) (exp_nonneg _)) (faces_nonneg hk _ _)

lemma joint_measurable (Λ : Region) (κ t : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (joint (Λ := Λ) κ t n)) := by
  have ha : Measurable (fun u : BondArray Λ × Sample Λ => penalty t (field u.2) (D u.1)) :=
    (continuous_inner.measurable.comp (((field_measurable Λ).comp measurable_snd).sub
      (continuous_D.measurable.comp measurable_fst))).div_const (2*t)
  exact (((continuous_prior t).measurable.comp measurable_fst).neg.exp.mul ha.neg.exp).mul
    ((faces_measurable _ _ _).comp measurable_snd)

lemma joint_formula (ht : 0 < t) (κ : ℝ) (n : ℕ) (p : Sample Λ) (Z : BondArray Λ) :
    joint κ t n Z p = exp (-post t (Z-field p)) * density κ n (gamma t) p := by
  rw [joint,density,← mul_assoc,← exp_add,← exp_add]
  congr 2
  linarith only [complete ht (field p) Z]

lemma joint_integral (ht : 0 < t) (κ : ℝ) (n : ℕ) (p : Sample Λ) :
    (∫ Z, joint κ t n Z p) = normalization Λ t * density κ n (gamma t) p := by
  simp_rw [joint_formula ht]
  rw [integral_mul_const,integral_sub_right_eq_self (fun Z => exp (-post t Z)) (field p)]
  rfl

lemma gamma_pos (ht : 0 < t) : 0 < gamma t := by unfold gamma; positivity

theorem joint_integrable (Λ : Region) (hk : 1 ≤ κ) (ht : 0 < t) (n : ℕ) :
    Integrable (Function.uncurry (joint κ t n)) (volume.prod (reference Λ)) := by
  apply (integrable_prod_iff' (joint_measurable Λ _ _ _).aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro p
    have hi := (measurePreserving_sub_right volume (field p)).integrable_comp_of_integrable
      (post_integrable Λ ht)
    simp only [Function.uncurry,joint_formula ht]
    exact hi.mul_const _
  · simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (joint_nonneg hk _ _ _ _),
      joint_integral ht]
    exact (density_integrable Λ hk _ (gamma_pos ht)).const_mul _

lemma joint_bare (κ t : ℝ) (n : ℕ) (Z : BondArray Λ) (p : Sample Λ) :
    (joint κ t n Z p:ℂ) = (exp (-prior t Z):ℂ) * bare Λ κ t n (liftArray (D Z)) p := by
  have he : sampleField Λ p - liftArray (D Z) = liftArray (field p-D Z) := by
    funext i
    simp [field,liftArray,sampleField]
  rw [joint,bare,he,heat_real,penalty,facesWeight,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_prod,mul_assoc,neg_div]

def marginal (κ t : ℝ) (n : ℕ) (Z : BondArray Λ) :=
  ∫ p, joint κ t n Z p ∂reference Λ

theorem marginal_integrable (Λ : Region) (hk : 1 ≤ κ) (ht : 0 < t) (n : ℕ) :
    Integrable (marginal (Λ := Λ) κ t n) := (joint_integrable Λ hk ht n).integral_prod_left

theorem marginal_mass (Λ : Region) (hk : 1 ≤ κ) (ht : 0 < t) (n : ℕ) :
    (∫ Z : BondArray Λ, marginal κ t n Z) =
      normalization Λ t * ∫ p, density κ n (gamma t) p ∂reference Λ := by
  have h := integral_integral_swap (f := joint κ t n) (joint_integrable Λ hk ht n)
  unfold marginal
  rw [h]
  simp_rw [joint_integral ht,integral_const_mul]

theorem marginal_pos (Λ : Region) (hk : 1 ≤ κ) (ht : 0 < t) (hn : 0 < n) :
    0 < ∫ Z : BondArray Λ, marginal κ t n Z := by
  rw [marginal_mass Λ hk ht]
  exact mul_pos (normalization_pos _ ht) (density_mass _ hk hn (gamma_pos ht))

lemma joint_inserted (hk : 1 ≤ κ) (ht : 0 < t) (n : ℕ) {χ : Disp Λ → ℂ}
    (hm : Measurable χ) (hb : ∀ z, ‖χ z‖ ≤ 1) :
    Integrable (fun u : BondArray Λ × Sample Λ => (joint κ t n u.1 u.2:ℂ)*χ u.2.2)
      (volume.prod (reference Λ)) := by
  refine (joint_integrable Λ hk ht n).mono' (((joint_measurable Λ _ _ _).complex_ofReal.mul
    (hm.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (joint_nonneg hk _ _ _ _)]
  exact mul_le_of_le_one_right (joint_nonneg hk _ _ _ _) (hb _)

lemma integral_joint_inserted (κ t : ℝ) (n : ℕ) (Z : BondArray Λ) (χ : Disp Λ → ℂ)
    (hi : Integrable (fun p : Sample Λ => (joint κ t n Z p:ℂ)*χ p.2) (reference Λ)) :
    (∫ p : Sample Λ, (joint κ t n Z p:ℂ)*χ p.2 ∂reference Λ) =
      (exp (-prior t Z):ℂ) * smoothed Λ κ t n (D Z) χ := by
  rw [reference,integral_prod_symm _ hi,smoothed,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only
  simp_rw [joint_bare,integral_mul_const,integral_const_mul]
  ring

theorem marginal_eq (hk : 1 ≤ κ) (ht : 0 < t) (n : ℕ) (Λ : Region) :
    ∀ᵐ Z : BondArray Λ, (marginal κ t n Z:ℂ) =
      (exp (-prior t Z):ℂ) * smoothed Λ κ t n (D Z) (fun _ => 1) := by
  have hi := joint_inserted hk ht n (χ := fun _ : Disp Λ => 1) measurable_const (fun _ => norm_one.le)
  filter_upwards [hi.prod_right_ae] with Z hZ
  simpa only [mul_one,integral_complex_ofReal,marginal] using
    integral_joint_inserted κ t n Z (fun _ => 1) hZ

end Melting.Upper.Gaussian
