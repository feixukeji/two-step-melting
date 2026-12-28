import Melting.Fine.Position.Result
import Melting.Fine.Lower.Result
import Melting.Fine.Strain.Result
import Melting.Fine.Susceptibility
import Melting.Fine.Upper.Result
import Melting.Fine.Formula
import Melting.Fine.Lengths

/-! A common temperature interval and common constants for Theorem 2. -/
noncomputable section
open Orientation Real
namespace Melting.Fine
variable {w β C c D d ε ε' : ℝ}

lemma error_mono (hb : 0 < β) (hC : 0 < C) (hD : C ≤ D) (hd : d ≤ c) :
    error C c β ≤ error D d β :=
  mul_le_mul hD (exp_monotone (div_le_div_of_nonneg_right (neg_le_neg hd) hb.le))
    (exp_nonneg _) (hC.le.trans hD)

lemma error_small (hb : 0 < β) (hC : 0 < C) (h : β ≤ c/(1+C)) :
    error C c β < 1 := by
  have hc : 1+C ≤ c/β := (le_div_iff₀ hb).mpr
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp h)
  rw [error,neg_div,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
  linarith [add_one_le_exp (c/β)]

lemma separation_nn (Λ : Region) (x y : T) : 0 ≤ separation Λ x y := by
  have hh (i) : 0 ≤ depth Λ i := by
    obtain ⟨z,_,hz⟩ := (Set.infinite_univ (α := T)).exists_notMem_finset Λ
    refine le_csInf ⟨_,z,hz,rfl⟩ ?_
    rintro _ ⟨_,_,rfl⟩
    exact sqrt_nonneg _
  exact le_min (sqrt_nonneg _) (add_nonneg (hh x) (hh y))

lemma Position.weaken (h : Position w β C c) (hb : 0 < β) (hC : 0 < C)
    (hD : C ≤ D) (hd : d ≤ c) : Position w β D d := by
  intro v hv Λ hΛ x y
  obtain ⟨hl,hu⟩ := h v hv Λ hΛ x y
  exact ⟨hl,hu.trans (mul_le_mul hD (exp_monotone (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hd) (separation_nn _ _ _)) hb.le))
    (exp_nonneg _) (hC.le.trans hD))⟩

lemma eta_pos (hw : 0 < w) (hb : 0 < β) : 0 < eta₀ w β := by
  unfold eta₀ area; positivity

lemma SixUpper.weaken (h : SixUpper w β ε) (hw : 0 < w) (hb : 0 < β)
    (he : ε ≤ ε') : SixUpper w β ε' := by
  intro δ hd
  obtain ⟨M,hM,hu⟩ := h δ hd
  refine ⟨M,hM,fun Λ x y hxy => (hu _ _ _ hxy).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith [hxy.2.1])
    (mul_le_mul_of_nonneg_right (by linarith) (eta_pos hw hb).le)) hM.le

def ExplicitSpectrum : Prop :=
  ∀ w : ℝ, 0 < w → ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
    ∀ β : ℝ, 0 < β → β ≤ b → error C c β < 1 ∧
      (1 - error C c β ≤ chi w β ∧ chi w β ≤ 1) ∧ Formula w β

theorem combine (osc : ∀ w : ℝ, 0 < w → ∃ b : ℝ, 0 < b ∧
      ∀ β : ℝ, 0 < β → β ≤ b → VanishingOscillation w β) :
    Melting.Theorem2 ∧ ExplicitSpectrum := by
  suffices h : ∀ w : ℝ, 0 < w → ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, 0 < β → β ≤ b → error C c β < 1 ∧ Position w β C c ∧ SixLower w β ∧
      SixUpper w β (error C c β) ∧ Elastic w β ∧ Spectrum w β C (error C c β) ∧
      (1 - error C c β ≤ chi w β ∧ chi w β ≤ 1) ∧ Formula w β by
    constructor
    · intro w hw
      obtain ⟨b,C,c,hb,hC,hc,h⟩ := h w hw
      refine ⟨b,C,c,hb,hC,hc,fun β hβ hu => ?_⟩
      obtain ⟨he,h₁,h₂,h₃,h₄,h₅,_⟩ := h β hβ hu
      exact ⟨he,h₁,h₂,h₃,h₄,h₅⟩
    · intro w hw
      obtain ⟨b,C,c,hb,hC,hc,h⟩ := h w hw
      refine ⟨b,C,c,hb,hC,hc,fun β hβ hu => ?_⟩
      obtain ⟨he,_,_,_,_,_,h₁,h₂⟩ := h β hβ hu
      exact ⟨he,h₁,h₂⟩
  intro w hw
  obtain ⟨a,P,p,ha,hP,hp,ht⟩ := position w hw
  obtain ⟨b,A,u,hb,hA,hu,hang⟩ := six_upper w hw
  obtain ⟨d,S,v,hd,hS,hv,hchi⟩ := chi_bounds w hw
  obtain ⟨e,he,hel⟩ := elastic w hw
  obtain ⟨f,hf,hosc⟩ := osc w hw
  let C := max (max P A) (max S (transConst w))
  let c := min p (min u v)
  have hPc : P ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hAc : A ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hSc : S ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hTc : transConst w ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC := hP.trans_le hPc
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min (min (min a b) (min d e)) (min f (c/(1+C))),C,c,by positivity,hC,hc,?_⟩
  intro β hβ h
  simp only [le_min_iff] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅,h₆⟩ := h
  have h₇ := error_mono hβ hA hAc (show c ≤ u from (min_le_right _ _).trans (min_le_left _ _))
  have h₈ := error_mono hβ hS hSc (show c ≤ v from (min_le_right _ _).trans (min_le_right _ _))
  have hl := (sub_le_sub_left h₈ 1).trans (hchi β hβ h₃).1.1
  refine ⟨error_small hβ hC h₆,(ht β hβ h₁).weaken hβ hP hPc (min_le_left _ _),
    six_lower w β hw hβ,(hang β hβ h₂).weaken hw hβ h₇,hel β hβ h₄,
    spectrum_of_scalar hw hβ hTc (hosc β hβ h₅) hl,?_,with_formula hw hβ (hosc β hβ h₅)⟩
  rw [chi_eq hw hβ]
  exact ⟨hl,(susceptibility_bounds hw hβ).2⟩

end Melting.Fine
