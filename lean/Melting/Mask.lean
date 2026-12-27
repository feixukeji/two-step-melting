import Melting.AddSquares

noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Melting

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] [NeZero μ] {Γ : AddSubgroup G}
  {q : G → ℝ} {F : G →+ ℝ} {ι : Type} {L : ι → G →+ ℝ}

set_option linter.unusedSectionVars false

def mask (p : G → ℝ) (x : G) := if p x = 0 then (1:ℝ) else 0

lemma mask_limit (p : G → ℝ) (hm : Measurable p) (hn : ∀ z, 0 ≤ p z)
    (f : G → ℝ) (hi : Integrable f μ) :
    Tendsto (fun a : ℝ => ∫ z, f z * exp (-a*p z) ∂μ) atTop
      (𝓝 (∫ z, f z * mask p z ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi.norm
  · filter_upwards with z
    by_cases hz : p z = 0
    · simpa [hz,mask] using tendsto_const_nhds (x := f z) (f := (atTop : Filter ℝ))
    · have hp := lt_of_le_of_ne (hn z) (Ne.symm hz)
      have h := tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hp))
      simpa [mask,hz,neg_mul,Function.comp_def] using h.const_mul (f z)
  · exact Eventually.of_forall fun a => hi.aestronglyMeasurable.mul
      ((measurable_const.mul hm).exp.aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hn z)))

theorem pin_rows (h : CellLaw μ Γ) (hq : QuadraticLaw μ Γ q) (hf : Character Γ F)
    (hl : Rows Γ L) (S : Finset ι) :
    Improves μ F (gauss q) (fun x => gauss q x * mask (squares S L) x) := by
  have h₁ := mask_limit _ (hl.measurable S) (squares_nonneg S L) _ hq.integrable
  have h₂ := mask_limit _ (hl.measurable S) (squares_nonneg S L) _ (hf.int_mul hq.integrable)
  unfold Improves
  simp_rw [mul_right_comm (gauss q _) (mask _ _) (wave F _)]
  refine le_of_tendsto_of_tendsto (h₁.const_mul _) (h₂.const_mul _) ?_
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with a ha
  have hh := add_squares h hq hf hl S (show 0 < a from ha)
  have he (z) : gauss (fun x => q x + a * squares S L x) z =
      gauss q z * exp (-a * squares S L z) := by simp [gauss,exp_add,mul_comm]
  unfold Improves at hh
  simp_rw [he,mul_right_comm (gauss q _) (exp _) (wave F _)] at hh
  exact hh

end Melting
