import Melting.Upper.Cauchy

noncomputable section
open Orientation Real Metric
namespace Melting.Upper.Cauchy

variable {I : Type} [Fintype I]

def realArray (X : I → CV) := fun i => realPart (X i)
def imagArray (X : I → CV) := fun i => imaginary (X i)

def ReEmbed (X : I → V) := fun i => liftR (X i)
lemma reEmbed_norm (X : I → V) : ‖ReEmbed X‖ = ‖X‖ := by
  have he (i : I) : ‖ReEmbed X i‖ = ‖X i‖ := by simp [ReEmbed,liftR,Prod.norm_def]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i; rw [he]; exact norm_le_pi_norm _ _
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i; rw [← he]; exact norm_le_pi_norm _ _

def line (x y : I → V) (z : ℂ) := ReEmbed x + z • ReEmbed y

omit [Fintype I] in
lemma line_real (x y : I → V) (r : ℝ) : line x y r = ReEmbed (x+r • y) := by
  funext i
  simp [line,ReEmbed,liftR,Complex.real_smul]

omit [Fintype I] in
lemma line_end (X : I → CV) :
    line (realArray X) (imagArray X) Complex.I = X := by
  funext i
  exact Melting.Upper.line_I _

def Controlled (Φ : (I → CV) → ℂ) (M : ℝ) :=
  (∀ x, (Φ (ReEmbed x)).im = 0) ∧
  ∀ x y, ‖y‖ ≤ 1 →
    DifferentiableOn ℂ (Φ ∘ line x y) (ball 0 1) ∧
    ∀ z ∈ ball (0:ℂ) 1, ‖Φ (line x y z)‖ ≤ M

lemma rescale (x y : I → V) (z : ℂ) (h : y ≠ 0) :
    line x (‖y‖⁻¹ • y) (z * ‖y‖) = line x y z := by
  have hn := norm_ne_zero_iff.mpr h
  have he : ReEmbed (‖y‖⁻¹ • y) = ((‖y‖:ℂ)⁻¹) • ReEmbed y := by
    funext i
    simp [ReEmbed,liftR]
  rw [line,he,smul_smul,mul_inv_cancel_right₀ (by exact_mod_cast hn)]
  rfl

lemma Controlled.cost {Φ : (I → CV) → ℂ} {M : ℝ} (h : Controlled Φ M)
    (X : I → CV) (x : I → V) (hr : ‖realArray X - x‖ ≤ 1/4) (hi : ‖imagArray X‖ ≤ 1/4) :
    |(Φ X).re-(Φ (ReEmbed x)).re| ≤
      16*M*‖imagArray X‖^2+4*M*‖realArray X-x‖ := by
  apply (abs_sub_le _ (Φ (ReEmbed (realArray X))).re _).trans
  apply add_le_add
  · by_cases hz : imagArray X = 0
    · have he := line_end X
      rw [hz,line,show ReEmbed (0:I → V) = 0 by funext; simp [ReEmbed,liftR],
        smul_zero,add_zero] at he
      rw [hz,he]; simp
    let y := ‖imagArray X‖⁻¹ • imagArray X
    have hy : ‖y‖ ≤ 1 := by simp [y,norm_smul,hz]
    obtain ⟨hd,hb⟩ := h.2 (realArray X) y hy
    let z := Complex.I * ‖imagArray X‖
    have he : ‖z‖ = ‖imagArray X‖ := by simp [z]
    have ht := imaginary_cost hd hb (fun r _ => by rw [Function.comp_apply,line_real]; exact h.1 _)
      (he.le.trans hi) (by simp [z])
    rw [he,Function.comp_apply,Function.comp_apply,show line (realArray X) y z = X from
      (rescale _ _ _ hz).trans (line_end X)] at ht
    simpa only [line,zero_smul,add_zero] using ht
  · let y := realArray X - x
    by_cases hz : y = 0
    · rw [show realArray X = x from sub_eq_zero.mp hz]; simp
    obtain ⟨hd,hb⟩ := h.2 x (‖y‖⁻¹ • y) (by simp [norm_smul,hz])
    have he : ‖(1:ℂ) * ‖y‖‖ = ‖y‖ := by simp
    have ht := linear hd hb (he.le.trans (show ‖y‖ ≤ 1/2 by unfold y; linarith))
    rw [he,Function.comp_apply,Function.comp_apply,rescale _ _ _ hz] at ht
    have hh : line x y 1 = ReEmbed (realArray X) := by
      simpa [y] using line_real x y 1
    rw [hh,show line x (‖y‖⁻¹ • y) 0 = ReEmbed x by simp [line]] at ht
    exact (Complex.abs_re_le_norm _).trans ht

end Melting.Upper.Cauchy
