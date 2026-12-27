import Orientation.Infinite.Balance

/-! The two marginals of the exchange-invariant pair give the finite DLR identity. -/
noncomputable section
open MeasureTheory Filter
namespace Orientation.Infinite

variable {Λ Δ : Region} {w : Core} {w₀ β R : ℝ} {g : State → ℝ}

theorem gibbs_consistent (hw : admissibleCore w₀ w) (hb : 0 < β) (h : Λ ⊆ Δ)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) :
    gibbs Δ w β (fun s => resample Λ w β s g) = gibbs Δ w β g := by
  let ν := (reference Δ).prod (reference Λ)
  let D := pairWeight Δ Λ w β
  let X : Sample Δ × Sample Λ → State := fun z => fill Δ 0 z.1
  let F := fun z => D z * g (X z)
  have hm : Measurable F := (pair_meas Δ Λ w β).mul
    (hg.comp ((cont_free Δ).measurable.comp measurable_fst))
  obtain ⟨hi,hi'⟩ := pair_int Δ Λ hw hb
  have hf : Integrable F ν := by
    refine (hi.norm.mul_const R).mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [show F z = D z * g (X z) from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left (hR _) (norm_nonneg _)
  have he := exchange_ref h
  have hh : (∫ z, F (exchange z) ∂ν) = (∫ z, F z ∂ν) := by
    rw [← integral_map he.measurable.aemeasurable hm.aestronglyMeasurable,he.map_eq]
  change (∫ z, (F ∘ exchange) z ∂(reference Δ).prod (reference Λ)) = (∫ z, F z ∂(reference Δ).prod (reference Λ)) at hh
  rw [integral_prod _ (he.integrable_comp_of_integrable hf),integral_prod F hf] at hh
  unfold gibbs resample
  congr 1
  refine Eq.trans ?_ (hh.trans ?_)
  · apply integral_congr_ae
    filter_upwards with p
    simp only [Function.comp_apply,F,X,D,pair_exchange h]
    simp only [exchange,fill_sub h,pairWeight,div_mul_eq_mul_div,mul_assoc,
      integral_div,integral_const_mul]
    rw [mul_div_assoc]
  · apply integral_congr_ae
    filter_upwards with p
    simp only [F,D,X,integral_mul_const,hi']

end Orientation.Infinite
