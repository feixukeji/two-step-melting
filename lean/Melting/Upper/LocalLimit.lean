import Melting.Upper.Center

/-! The real estimate (12) with no restriction on the center, and its transfer
to complex tilts with a quadratic cumulant estimate. -/
noncomputable section
open Orientation MeasureTheory Real
namespace Melting.Upper

def ell (κ : ℝ) (h : V) := log (normalizer κ h) - log (normalizer κ 0)
def ampMin (K : ℝ) := (∫ k, gauss (momentBound (tailConst K)) k) / (2*π)^2
def limitConst (K : ℝ) :=
  |realError (atomConst K) (momentBound (tailConst K))| / ampMin K + 1

lemma ampMin_pos (K : ℝ) : 0 < ampMin K := by
  have h : 0 < momentBound (tailConst K) := massBound_pos _
  exact div_pos (integral_exp_pos (gauss_integrable h)) (by positivity)

lemma limitConst_pos (K : ℝ) : 0 < limitConst K := by
  have h := ampMin_pos K
  unfold limitConst
  positivity

variable {κ K : ℝ} {n : ℕ} {L A : CV → ℂ}

lemma amp_lower (hk : 1 ≤ κ) (hu : κ ≤ K) (g : V) : ampMin K ≤ amp κ g := by
  have H := law_centered hk hu g
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply integral_mono (gauss_integrable (massBound_pos _)) H.fourier.int_leading
  intro k
  change exp (-momentBound (tailConst K) * ‖k‖^2) ≤ exp (-halfVar _ _ k)
  rw [exp_le_exp,neg_mul]
  exact neg_le_neg (H.var_sum k).2.2

lemma exp_tilt (hk : 1 ≤ κ) (g : V) (b : T) :
    law κ g b = law κ 0 b * exp (dot g (vec b) - ell κ g) := by
  have hz := normalizer_pos hk 0
  have hg := normalizer_pos hk g
  rw [ell,exp_sub,exp_sub,exp_log hz,exp_log hg,law,law,weight,weight,logWeight,logWeight,
    exp_sub,exp_sub,show dot 0 (vec b) = 0 by simp [dot],exp_zero]
  field_simp

lemma tilted_W (hk : 1 ≤ κ) (hL : ∀ g, L (liftR g) = (ell κ g:ℂ))
    (g : V) (n : ℕ) (b : T) :
    tilted n (W κ n b) (vec b) L (liftR g) = (conv (law κ g) n b : ℂ) := by
  symm
  apply tilt_conv
  intro i
  rw [exp_tilt hk g i,tilted,hL]
  simp [pair,dot,liftR]

lemma norm_tilted_W (hk : 1 ≤ κ) (hL : ∀ g, L (liftR g) = (ell κ g:ℂ))
    (h : CV) (n : ℕ) (b : T) : ‖tilted n (W κ n b) (vec b) L (proj h)‖ ≤ 1 := by
  rw [proj,tilted_W hk hL,Complex.norm_real,Real.norm_eq_abs]
  have H := law_envelope hk le_rfl (realPart h)
  exact conv_le H.nonneg H.total _ _

lemma relative_error (hk : 1 ≤ κ) (hu : κ ≤ K) (hn : 0 < n) (g : V) (b : T) :
    |n * conv (law κ g) n b / amp κ g - 1| ≤
      limitConst K / n * (1+‖vec b - (n:ℝ) • mean κ g‖^2) := by
  have hm := ampMin_pos K
  have ha := amp_lower hk hu g
  have hp := hm.trans_le ha
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,norm_sub_rev]
  apply (div_le_div_of_nonneg_right (gaussian_local_limit hk hu g hn b) hp.le).trans
  rw [mul_div_right_comm,div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ (le_add_of_nonneg_right one_pos.le)
  exact (div_le_div_of_nonneg_right (le_abs_self _) hp.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) hm ha)

lemma real_ratio (hk : 1 ≤ κ) (hu : κ ≤ K) (hn : 0 < n) (g : V) (b : T)
    (hL : ∀ x, L (liftR x) = (ell κ x:ℂ)) (hA : A (liftR g) = (log (amp κ g):ℂ)) :
    ‖ratio n (W κ n b) (vec b) L A (liftR g) - 1‖ ≤
      limitConst K / n * (1+‖vec b - (n:ℝ) • mean κ g‖^2) := by
  have hp := (ampMin_pos K).trans_le (amp_lower hk hu g)
  rw [ratio,tilted_W hk hL,hA,Complex.exp_neg,← Complex.ofReal_exp,exp_log hp,← div_eq_mul_inv]
  have eq : ((n:ℝ):ℂ) * (conv (law κ g) n b:ℂ) / (amp κ g:ℂ) - 1 =
      ((n * conv (law κ g) n b / amp κ g - 1 : ℝ):ℂ) := by push_cast; rfl
  rw [eq,Complex.norm_real,Real.norm_eq_abs]
  exact relative_error hk hu hn _ _

/-- For each real center, the same tilt works for every lattice atom. -/
theorem real_uniform (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 1 ≤ κ → κ ≤ K → ∀ n : ℕ, 0 < n → ∀ q : V,
      ∃ g : V, (n:ℝ) • mean κ g = q ∧ ∀ b : T,
        |n * W κ n b * exp (dot g (vec b) - n * ell κ g) / amp κ g - 1| ≤
          C / n * (1+‖vec b - q‖^2) := by
  refine ⟨limitConst K,limitConst_pos K,?_⟩
  intro κ hk hu n hn q
  obtain ⟨g,hg⟩ := mean_onto hk ((n:ℝ)⁻¹ • q)
  have he : (n:ℝ) • mean κ g = q := by rw [hg,smul_inv_smul₀ (by positivity)]
  refine ⟨g,he,fun b => ?_⟩
  let l := fun z => (ell κ (realPart z):ℂ)
  have hl (x : V) : l (liftR x) = (ell κ x:ℂ) := by simp [l,realPart,liftR]
  have ht : W κ n b * exp (dot g (vec b) - n * ell κ g) = conv (law κ g) n b := by
    apply Complex.ofReal_injective
    rw [← tilted_W hk hl,tilted,hl]
    simp [pair,dot,liftR]
  rw [mul_assoc,ht,← he]
  exact relative_error hk hu hn _ _

/-- Estimate (12) in a complex tube. The needed bounds on the analytic charts
are stated at a single pair of points. In particular no bound on |g| occurs. -/
theorem complex_uniform (hk : 1 ≤ κ) (hu : κ ≤ K) (hn : 0 < n)
    {C : ℝ} (hC : limitConst K ≤ C) {g : V} {h : CV} {q : V}
    (he : (n:ℝ) • mean κ g = q)
    (hL : ∀ x, L (liftR x) = (ell κ x:ℂ)) (hA : A (liftR g) = (log (amp κ g):ℂ))
    (hd : ‖h-liftR g‖ ≤ C/n) (ha : ‖A h - A (liftR g)‖ ≤ C/n) (ha' : -(A h).re ≤ C)
    (hr : ‖remLog n L q (liftR g) h‖ ≤ C/n)
    (hr' : ‖remLog n L q (liftR g) (proj h)‖ ≤ C/n) (b : T) :
    ‖ratio n (W κ n b) (vec b) L A h - 1‖ ≤ tubeConst C / n * (1 + ‖vec b-q‖^2) := by
  apply complex_local_limit ((limitConst_pos _).trans_le hC) (by exact_mod_cast hn)
    _ (norm_tilted_W hk hL h n b) hd ha ha' hr hr'
  rw [← he]
  exact (real_ratio hk hu hn g b hL hA).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _)) (by positivity))

end Melting.Upper
