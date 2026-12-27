import Orientation.Spectrum

/-! Plane waves at actual triangular face centers. No boundary-edge correction. -/
noncomputable section
open MeasureTheory Real
namespace Orientation

def LipVariance (Λ : Region) (E : Expectation) (r : ℝ) : Prop :=
  ∀ (h : Face → V) (L₂ : ℝ), 0 ≤ L₂ →
    (∀ f ∈ faces Λ, ∀ g ∈ faces Λ, sq (h f - h g) ≤ L₂ * sq (center f - center g)) →
    E (fun s => faceTest (faces Λ) h s ^ 2) ≤ r * (faces Λ).card * L₂

def polField (k : V) (ξ : Pol) (p : ℂ → ℝ) (f : Face) : V :=
  (p (star (ξ 0) * wave k f),p (star (ξ 1) * wave k f))

lemma amplitude_re (Λ : Region) (k : V) (ξ : Pol) (z : State) :
    (amplitude k ξ Λ z).re = faceTest (faces Λ) (polField k ξ Complex.re) z := by
  simp only [amplitude,Fin.sum_univ_two,qHat,Finset.mul_sum,← Finset.sum_add_distrib,
    faceTest,Complex.re_sum,← mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  simp [polField,wave,coord,dot]

lemma amplitude_im (Λ : Region) (k : V) (ξ : Pol) (z : State) :
    (amplitude k ξ Λ z).im = faceTest (faces Λ) (polField k ξ Complex.im) z := by
  simp only [amplitude,Fin.sum_univ_two,qHat,Finset.mul_sum,← Finset.sum_add_distrib,
    faceTest,Complex.im_sum,← mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  simp [polField,wave,coord,dot]

lemma phase_diff (x y : ℝ) : ‖phase x - phase y‖ ≤ |x-y| := by
  have h : phase x - phase y = (Complex.exp (Complex.I * ↑(x-y)) - 1) * phase y := by
    unfold phase
    rw [sub_mul,one_mul,← Complex.exp_add]
    push_cast
    ring_nf
  rw [h,norm_mul,show ‖phase y‖ = 1 from Complex.norm_exp_ofReal_mul_I y,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma wave_diff (k : V) (f g : Face) :
    ‖wave k f - wave k g‖^2 ≤ sq k * sq (center f - center g) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (phase_diff (dot k (center f)) (dot k (center g))) 2
  rw [sq_abs] at h
  apply h.trans
  simp only [sq,dot,Prod.fst_sub,Prod.snd_sub]
  linarith only [sq_nonneg (k.1*((center f).2-(center g).2) - k.2*((center f).1-(center g).1))]

lemma pol_lipschitz (k : V) (ξ : Pol) (p : ℂ → ℝ)
    (hp : ∀ x y, |p x - p y| ≤ ‖x-y‖) (f g : Face) :
    sq (polField k ξ p f - polField k ξ p g) ≤
      (sq k * ∑ i, ‖ξ i‖^2) * sq (center f - center g) := by
  have h (i : Axis) : (p (star (ξ i) * wave k f) - p (star (ξ i) * wave k g)) ^ 2 ≤
      ‖ξ i‖^2 * (sq k * sq (center f - center g)) := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) (hp (star (ξ i)*wave k f) (star (ξ i)*wave k g)) 2
    rw [sq_abs,← mul_sub,norm_mul,norm_star,mul_pow] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (wave_diff k f g) (sq_nonneg _))
  simp only [sq,dot,Prod.fst_sub,Prod.snd_sub,polField,Fin.sum_univ_two] at *
  linarith only [h 0,h 1]

lemma gibbs_amp (Λ : Region) (k : V) (ξ : Pol) {w : Core} {β w₀ : ℝ}
    (hw : admissibleCore w₀ w) (hb : 0 < β) :
    gibbs Λ w β (fun z => ‖amplitude k ξ Λ z‖^2) =
      gibbs Λ w β (fun z => faceTest (faces Λ) (polField k ξ Complex.re) z ^ 2) +
      gibbs Λ w β (fun z => faceTest (faces Λ) (polField k ξ Complex.im) z ^ 2) := by
  unfold gibbs resample
  simp_rw [complex_sq,amplitude_re,amplitude_im,mul_add]
  rw [integral_add ((Controlled.face _ _).moment hw hb 0 0 2)
    ((Controlled.face _ _).moment hw hb 0 0 2),add_div]

theorem spectrum_of_lip {Λ : Region} {w : Core} {β w₀ r : ℝ}
    (hw : admissibleCore w₀ w) (hb : 0 < β) (hn : Λ.Nonempty) (hr : 0 ≤ r)
    (hl : LipVariance Λ (gibbs Λ w β) r) :
    SpectrumBound Λ (gibbs Λ w β) 12 r := by
  intro k ξ
  have hs := spectrum_nonneg Λ k hw hb ξ
  refine ⟨hs.1,hs.2,?_⟩
  rw [spectrum_form Λ k hw hb,Complex.ofReal_re,gibbs_amp Λ k ξ hw hb]
  let L := sq k * ∑ i, ‖ξ i‖^2
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg' _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h₁ := hl (polField k ξ Complex.re) L hL (fun f _ g _ =>
    pol_lipschitz k ξ _ (fun x y => Complex.abs_re_le_norm (x-y)) f g)
  have h₂ := hl (polField k ξ Complex.im) L hL (fun f _ g _ =>
    pol_lipschitz k ξ _ (fun x y => Complex.abs_im_le_norm (x-y)) f g)
  have hc : (0:ℝ) < Λ.card := by exact_mod_cast Finset.card_pos.mpr hn
  have hf : ((faces Λ).card:ℝ) ≤ 6 * Λ.card := by exact_mod_cast card_faces_le Λ
  rw [div_le_iff₀ hc]
  apply (add_le_add h₁ h₂).trans
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hr) hL
  unfold L at *
  linarith only [h']

end Orientation
