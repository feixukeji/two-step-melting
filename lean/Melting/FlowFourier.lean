import Melting.SiteModes

noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Hot
open scoped Classical

variable {Λ : Region} {k : V} {a r : ℝ}

def freeBond (Λ : Region) (r : ℝ) (F : Edge → Offset) (x y : T) (k : V) (a : ℝ) (z : Sites Λ) :=
  unitPhase (insertion x y k a z) * ∏ i : ↥(edges Λ), thetaBond r (F i) (siteLink z i)

def freeIntegral (Λ : Region) (r : ℝ) (F : Edge → Offset) (x y : T) (k : V) (a : ℝ) :=
  ∫ z, freeBond Λ r F x y k a z ∂uniform Λ
def commonFactor (Λ : Region) (r : ℝ) := (pref r ^ 3) ^ Fintype.card ↥(edges Λ)

def normalizedFree (Λ : Region) (r : ℝ) (F : Edge → Offset) (x y : T) (k : V) (a : ℝ) :=
  (freeIntegral Λ r F x y k a / freeIntegral Λ r 0 0 0 0 0).re

lemma spread_injective (Λ : Region) : Function.Injective (spread (Λ := Λ)) := by
  intro z w he
  funext e
  simpa [spread,e.property] using congrFun he e.val

def integrand (F : Edge → Offset) (r : ℝ) (x y : T) (k : V) (a : ℝ) (l : Modes Λ)
    (z : Sites Λ) :=
  (amplitude r (fun i : ↥(edges Λ) => F i) l : ℂ) * unitPhase (mode x y k a l z)

lemma integrand_norm (F : Edge → Offset) (x y : T) (l : Modes Λ) (z : Sites Λ) :
    ‖integrand F r x y k a l z‖ = amplitude r (fun i : ↥(edges Λ) => F i) l := by
  rw [integrand,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (amplitude_nonneg _ _ _)]

lemma freeIntegral_eval (hr : 0 < r) (hr' : r ≤ π)
    (F : Edge → Offset) (x y : T) (hka : WithPeriod k a) :
    freeIntegral Λ r F x y k a = commonFactor Λ r * ∑' l : Modes Λ,
      (amplitude r (fun i : ↥(edges Λ) => F i) l : ℂ) *
        (if Balance Λ (edges Λ) x y k a (dualVec ∘ spread l) (dualZ ∘ spread l)
          then 1 else 0) := by
  let G := fun i : ↥(edges Λ) => F i
  let f := fun (l : Modes Λ) => integrand F r x y k a l
  have hm (l) : Integrable (f l) (uniform Λ) := by
    have hc : Continuous (f l) := continuous_const.mul
      (show Continuous (fun z => unitPhase (mode x y k a l z)) by
        have h := (mode x y k a l).continuous_of_finiteDimensional
        unfold unitPhase
        fun_prop)
    exact .of_bound hc.aestronglyMeasurable (amplitude r G l)
      (.of_forall fun z => (integrand_norm _ _ _ _ _).le)
  have hs : Summable fun l => ∫ z, ‖f l z‖ ∂uniform Λ := by
    simp only [f,integrand_norm,integral_const,probReal_univ,one_smul]
    exact amplitude_summable hr hr' G
  have h (z : Sites Λ) : freeBond Λ r F x y k a z = commonFactor Λ r * ∑' l, f l z :=
    product_fourier hr hr' G (fun i => siteLink z i) _
  unfold freeIntegral
  simp_rw [h]
  rw [integral_const_mul,← integral_tsum_of_summable_integral_norm hm hs]
  congr 1
  apply tsum_congr
  intro l
  unfold f integrand
  rw [integral_const_mul,annihilate _ (mode_int hka _ _ _)]
  simp only [mode_balance]

def current (M : Mark Λ) (r : ℝ) :=
  gaussianCurrent M r dualVec dualZ dualVec_zero dualZ_zero

lemma active_series {f : Flow → ℝ}
    (hs : ∀ z, f z ≠ 0 → ∀ e, e ∉ edges Λ → z e = 0) :
    ∑' z : Modes Λ, f (spread z) = ∑' z, f z := by
  apply (spread_injective Λ).tsum_eq
  intro z hz
  refine ⟨fun i => z i,?_⟩
  funext e
  by_cases he : e ∈ edges Λ <;> simp [spread,he,hs z hz e]

lemma free_numerator (hr : 0 < r) (hr' : r ≤ π) (M : Mark Λ) (x y : T)
    (hka : WithPeriod k a) :
    freeIntegral Λ r M.F x y k a =
      commonFactor Λ r * ((∑' z, (current M r).entry x y k a z : ℝ) : ℂ) := by
  rw [freeIntegral_eval hr hr' _ _ _ hka,
    ← active_series (Λ := Λ) (f := (current M r).entry x y k a) (by
      intro z hz; unfold Current.entry at hz; split at hz
      next h => exact h.1
      · contradiction), Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro z
  have hz : ∀ e ∉ edges Λ, spread z e = 0 := by intro e he; simp [spread,he]
  have he : (current M r).weight (spread z) = amplitude r (fun i : ↥(edges Λ) => M.F i) z := by
    rw [Current.weight,← Finset.prod_attach (edges Λ)]
    simp only [amplitude,Finset.univ_eq_attach]
    apply Finset.prod_congr rfl
    intro i _
    simp [current,gaussianCurrent,spread,i.property]
  rw [Current.entry]
  simp only [Current.allowed,he, and_iff_right (show ∀ e ∉ edges Λ, spread z e = 0 from hz)]
  change _ = ((if Balance Λ (edges Λ) x y k a (dualVec ∘ spread z) (dualZ ∘ spread z)
    then amplitude r (fun i : ↥(edges Λ) => M.F i) z else 0 : ℝ) : ℂ)
  split <;> simp

def blank (Λ : Region) : Mark Λ := ⟨∅,Finset.empty_subset _,0,fun _ _ => rfl⟩

theorem normalizedFree_eq (hr : 0 < r) (hr' : r ≤ π) (M : Mark Λ) (x y : T)
    (hka : WithPeriod k a) :
    normalizedFree Λ r M.F x y k a = (current M r).correlation x y k a := by
  have h₀ : WithPeriod 0 0 := by
    exact ⟨⟨⟨0,by simp [dot]⟩,⟨0,by simp [dot]⟩⟩,0,by simp⟩
  have hf : commonFactor Λ r ≠ 0 := by
    have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold commonFactor pref
    exact pow_ne_zero _ (pow_ne_zero _ (one_div_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hc))))
  have hb : freeIntegral Λ r 0 0 0 0 0 = commonFactor Λ r * (current M r).partition :=
    free_numerator hr hr' (blank Λ) 0 0 h₀
  rw [normalizedFree,free_numerator hr hr' M x y hka,hb,mul_div_mul_left _ _ hf,
    ← Complex.ofReal_div,Complex.ofReal_re]
  rfl

end Melting.Hot
