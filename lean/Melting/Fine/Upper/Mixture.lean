import Melting.Fine.Upper.Modes
import Melting.Fine.Upper.Estimate

/-! Exact integration of the auxiliary scalar. All resulting Fourier
weights are real and nonnegative. -/
noncomputable section
open Orientation Orientation.Joint Real MeasureTheory Finset
open Melting.Upper.Block
open scoped Classical
namespace Melting.Fine.Upper

abbrev joint (Λ : Region) := (reference Λ).prod (volume : Measure ℝ)
variable {Λ : Region}
def density (r a : ℝ) (U : Edge → V) (z : Sample Λ × ℝ) :=
  exp (-a*z.2^2) * mass r U z.2 z.1
def arg (F : Edge → V) (z : Sample Λ × ℝ) := test F (bondsAt Λ z.1)
def integral (Λ : Region) (r a : ℝ) (U F : Edge → V) :=
  ∫ z, density r a U z * cos (arg F z) ∂joint Λ

variable {r a : ℝ} {U F : Edge → V}

lemma arg_meas (Λ : Region) (F) : Measurable (arg (Λ := Λ) F) := by
  exact (test_cont Λ F).measurable.comp measurable_fst

lemma int_probe (hi : Integrable (density r a U) (joint Λ)) (F) :
    Integrable (fun z => density r a U z * cos (arg F z)) (joint Λ) := by
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul (arg_meas Λ F).cos.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul,Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

lemma integral_eq (hr : 0 < r) (hu : r ≤ π) (ha : 0 < a)
    (hi : Integrable (density r a U) (joint Λ)) (F) :
    integral Λ r a U F = factor Λ r * (∫ t : ℝ, exp (-a*t^2)) *
      series Λ (num Λ (π/r) a (gain Λ F U) U F) := by
  let w := fun j : Slip Λ => entry Λ (shifted (edges Λ) (π/r) F) (spread j)
  let v := fun j : Slip Λ => freq Λ U F (spread j)
  let f := fun j t => w j * (exp (-a*t^2)*cos (t*v j))
  have hw : Summable w := (entry_sum hr hu F).comp_injective (spread_inj Λ)
  have hb (j) : Integrable (f j) ∧ (∫ t, f j t) =
      (∫ t : ℝ, exp (-a*t^2)) * (w j * damp a (v j)) := by
    obtain ⟨ht,hh⟩ := bell_wave ha 0 (v j) 0
    simp only [bell,sub_zero,zero_mul,zero_add,cos_zero,mul_one] at ht hh
    refine ⟨ht.const_mul _,?_⟩
    unfold f damp
    rw [integral_const_mul,hh]; ring
  have hs : Summable (fun j => ∫ t, ‖f j t‖) := by
    apply Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
      _ (hw.norm.mul_right (∫ t : ℝ, exp (-a*t^2)))
    intro j
    rw [← integral_const_mul]
    apply integral_mono (hb j).1.norm ((integrable_exp_neg_mul_sq ha).const_mul _)
    intro t
    dsimp only [f]
    rw [norm_mul,norm_mul,Real.norm_eq_abs (exp _),
      abs_of_pos (exp_pos _),Real.norm_eq_abs (cos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (exp_nonneg _) (abs_cos_le_one _))
      (norm_nonneg _)
  have he : integral Λ r a U F = factor Λ r * ∫ t, ∑' j, f j t := by
    rw [integral,joint,integral_prod_symm _ (int_probe hi F),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hi.prod_left_ae] with t ht
    have hx : Integrable (mass r U t) (reference Λ) := by
      convert ht.const_mul ((exp (-a*t^2))⁻¹) using 1
      funext z
      change mass r U t z = _ * (exp (-a*t^2) * mass r U t z)
      rw [inv_mul_cancel_left₀ (exp_pos _).ne']
    simp only [density,arg,mul_assoc,integral_const_mul,mode_int hr hu _ _ t hx,
      f,w,v]
    rw [mul_left_comm]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by ring
  rw [he,← integral_tsum_of_summable_integral_norm (fun j => (hb j).1) hs]
  simp_rw [fun j => (hb j).2,tsum_mul_left]
  rw [← series_spread,mul_assoc]
  congr 2
  apply tsum_congr
  intro j
  simp only [w,v,freq,entry,num]
  split <;> simp

lemma base_zero (hr : 0 < r) (hu : r ≤ π) (hi : Integrable (mass r U 0) (reference Λ)) (F) :
    (∫ z, mass r U 0 z * cos (test F (bondsAt Λ z)) ∂reference Λ) =
      factor Λ r * series Λ (shifted (edges Λ) (π/r) F) := by
  rw [mode_int hr hu _ _ _ hi,← series_spread]
  simp

lemma series_bounds (hr : 0 < r) (hu : r ≤ π) (ha : 0 < a) (F : Edge → V)
    (hi : Integrable (mass r U 0) (reference Λ)) :
    SeriesBounds Λ (π/r) a U F := by
  have hs := entry_sum (Λ := Λ) hr hu 0
  rw [shifted_zero] at hs
  refine ⟨hs,entry_sum hr hu _,?_,?_,?_⟩
  · apply Summable.of_nonneg_of_le _ _ hs
    · intro j; unfold entry; split; exact num_nn _ _ _ _ _ _ _; exact le_rfl
    · intro j
      unfold entry; split
      · rw [den_eq]
        exact mul_le_of_le_one_right (wt_nn _ _ _) (exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      · exact le_rfl
  · have hz : Allowed Λ 0 := ⟨fun _ _ => rfl,fun z => by simp⟩
    apply hs.tsum_pos _ (0 : Flow)
    · simp [entry,hz,wt,price]
    · intro j; unfold entry; split; exact wt_nn _ _ _; exact le_rfl
  · apply le_of_mul_le_mul_left _ (factor_pos Λ hr)
    rw [← base_zero hr hu hi,← shifted_zero (edges Λ) (π/r),← base_zero hr hu hi]
    have h₀ (z : Sample Λ) : cos (test 0 (bondsAt Λ z)) = 1 := by simp [test,dot]
    simp_rw [h₀,mul_one]
    have ht := (probe_int (F := 2 • F) hi).re
    simp [probe,phase,Complex.exp_re,two_smul] at ht ⊢
    exact integral_mono ht hi fun z => mul_le_of_le_one_right (exp_nonneg _) (cos_le_one _)

end Melting.Fine.Upper
