import Melting.Upper.Spin

/-! Formula (smoothchar), using the unscaled variable Z. The angular row
acts on Z directly and the positive prefactor is bounded uniformly in m. -/
noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Upper.Gaussian

variable {Λ : Region} {t κ : ℝ} {n : ℕ}

def character (t : ℝ) (G : BondArray Λ →ₗ[ℝ] ℝ) (Z : BondArray Λ) :=
  (exp (-post t Z):ℂ) * phase (G Z)

theorem character_integral (ht : 0 < t) {G : BondArray Λ →ₗ[ℝ] ℝ} {U : BondArray Λ}
    (hU : Bpost Λ t U = G) :
    (∫ Z, character t G Z) = ((normalization Λ t * exp (-post t U):ℝ):ℂ) := by
  let F := fun (z : ℂ) (Y : BondArray Λ) =>
    Complex.exp (-((post t Y:ℂ) + z*(G Y) + z^2*post t U) +
      Complex.I*((G Y:ℂ)+z*(G U)))
  have hf (r : ℝ) (Y : BondArray Λ) : F r Y = character t G (r • U + Y) := by
    rw [character,post_line,hU,map_add,map_smul,smul_eq_mul,phase,
      Complex.ofReal_exp,← Complex.exp_add]
    unfold F
    push_cast
    congr 1; ring
  have h0 (Y : BondArray Λ) : F 0 Y = character t G Y := by simpa using hf 0 Y
  have hi (Y : BondArray Λ) : F Complex.I Y =
      ((exp (-post t U)*exp (-post t Y):ℝ):ℂ) := by
    have h : G U = 2*post t U := by rw [← hU,Bpost_diag]
    unfold F
    rw [h,← exp_add,Complex.ofReal_exp]
    push_cast
    congr 1
    linear_combination (post t U:ℂ)*Complex.I_sq
  have hd : Translate volume F := by
    refine ⟨?_,?_,?_,?_⟩
    · intro z _
      have h := continuous_post (Λ := Λ) t
      have hG := G.continuous_of_finiteDimensional
      apply Continuous.measurable _ |>.aestronglyMeasurable
      unfold F
      fun_prop
    · intro y
      unfold F
      fun_prop
    · let C := exp (12*post t U + 2*|G U|)
      refine ⟨fun Y => C*exp (-post (2*t) Y),
        (post_integrable Λ (by positivity : 0 < 2*t)).const_mul C,?_⟩
      intro z hz Y
      have hb := Bpost_bound ht U Y
      rw [hU] at hb
      have h2 : -post (2*t) Y = -post t Y / 2 := by
        unfold post; ring
      dsimp only
      rw [h2]
      exact gaussian_domination _ _ _ _ _ (post_nonneg ht _) hb (post_nonneg ht _) hz
    · apply Translate.by_shift
      intro r _
      exact ⟨r • U,fun y => (hf r y).trans (h0 _).symm⟩
  have he := hd.shift
  simp_rw [h0,hi,integral_complex_ofReal,integral_const_mul] at he
  rw [he,mul_comm (exp _)]
  rfl

lemma joint_char (ht : 0 < t) (κ : ℝ) (n : ℕ) {G : BondArray Λ →ₗ[ℝ] ℝ} {U : BondArray Λ}
    (hU : Bpost Λ t U = G) (p : Sample Λ) :
    (∫ Z, (joint κ t n Z p:ℂ)*phase (G Z)) =
      ((normalization Λ t*exp (-post t U):ℝ):ℂ) *
        ((density κ n (gamma t) p:ℂ) * phase (G (field p))) := by
  let a := (density κ n (gamma t) p:ℂ) * phase (G (field p))
  have he (Z : BondArray Λ) : (joint κ t n Z p:ℂ)*phase (G Z) =
      character t G (Z-field p) * a := by
    have hh : phase (G Z) = phase (G (Z-field p)) * phase (G (field p)) := by
      rw [← Orientation.Infinite.phase_add,map_sub,sub_add_cancel]
    rw [joint_formula ht,Complex.ofReal_mul,hh]
    unfold character a; ring
  simp_rw [he]
  rw [integral_mul_const,integral_sub_right_eq_self (character t G),character_integral ht hU]

theorem marginal_char (hk : 1 ≤ κ) (ht : 0 < t) (n : ℕ) {G : BondArray Λ →ₗ[ℝ] ℝ}
    {U : BondArray Λ} (hU : Bpost Λ t U = G) :
    (∫ Z, (marginal κ t n Z:ℂ) * phase (G Z)) =
      ((normalization Λ t*exp (-post t U):ℝ):ℂ) *
        ∫ p, (density κ n (gamma t) p:ℂ) * phase (G (field p)) ∂reference Λ := by
  let f := fun (Z : BondArray Λ) (p : Sample Λ) => (joint κ t n Z p:ℂ)*phase (G Z)
  have hm : Measurable (fun Z => phase (G Z)) := by
    have h := G.continuous_of_finiteDimensional
    unfold phase; fun_prop
  have hi : Integrable (Function.uncurry f) (volume.prod (reference Λ)) := by
    refine (joint_integrable Λ hk ht n).mono' (((joint_measurable Λ _ _ _).complex_ofReal.mul
      (hm.comp measurable_fst)).aestronglyMeasurable) (Filter.Eventually.of_forall fun u => ?_)
    simp only [Function.uncurry,f,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (joint_nonneg hk _ _ _ _)]
    exact le_rfl
  have he := integral_integral_swap hi
  unfold f at he
  simp_rw [joint_char ht κ n hU,integral_const_mul,integral_mul_const,integral_complex_ofReal] at he
  exact he

theorem smoothchar {L m : ℕ} {K α : ℝ} (hk : 1 ≤ 1+K) (ht : 0 < t) (hL : 0 < L) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ t*(α/L)^2 ∧
      cAng L m (gamma t) K α =
        exp a * (∫ Z, (marginal (1+K) t (L^2) Z:ℂ) * phase (source (hex m) (α/L) Z)).re /
          (∫ Z : Field m, marginal (1+K) t (L^2) Z) := by
  let Λ := hex m
  let G := source Λ (α/L)
  obtain ⟨U,hU⟩ := optimize ht G
  refine ⟨post t U,post_nonneg ht _,optimize_cost ht _ hU,?_⟩
  let d := density (Λ := Λ) (1+K) (L^2) (gamma t)
  have hd := density_integrable Λ hk (L^2) (gamma_pos ht)
  have hm : Measurable (fun p : Sample Λ => phase (G (field p))) := by
    have h := G.continuous_of_finiteDimensional.measurable.comp (field_measurable Λ)
    unfold phase
    exact (h.complex_ofReal.mul measurable_const).cexp
  have hi : Integrable (fun p => (d p:ℂ)*phase (G (field p))) (reference Λ) := by
    refine hd.norm.mono' (((density_measurable Λ _ _ _).complex_ofReal.mul hm).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul,phase_norm,mul_one,Complex.norm_real]
  have he (p : Sample Λ) :
      ((d p:ℂ)*phase (G (field p))).re = d p * cos (α * omega 0 (fill Λ 0 p) / L) := by
    rw [Complex.re_ofReal_mul,phase_re]
    change _ * cos (α/L * spin 0 (embed (field p))) = _
    rw [field_eq,spin_apply]
    unfold sampleB omega
    ring_nf
  have hre : (∫ p, (d p:ℂ)*phase (G (field p)) ∂reference Λ).re =
      ∫ p, d p * cos (α * omega 0 (fill Λ 0 p) / L) ∂reference Λ := by
    simpa only [RCLike.re_to_complex,he] using (integral_re hi).symm
  rw [cAng,coarse,coarse_eq,marginal_char hk ht _ hU,Complex.re_ofReal_mul,
    marginal_mass _ hk ht]
  change _ = exp (post t U) * ((normalization Λ t*exp (-post t U)) *
    (∫ p, (d p:ℂ)*phase (G (field p)) ∂reference Λ).re) / _
  rw [hre,exp_neg]
  have hN := (normalization_pos Λ ht).ne'
  have hE := (exp_pos (post t U)).ne'
  change (∫ p, d p * cos (α * omega 0 (fill Λ 0 p) / L) ∂reference Λ) / (∫ p, d p ∂reference Λ) =
    _ / (normalization Λ t * ∫ p, d p ∂reference Λ)
  have hD : 0 < ∫ p, d p ∂reference Λ := density_mass Λ hk (by positivity) (gamma_pos ht)
  field_simp

end Melting.Upper.Gaussian
