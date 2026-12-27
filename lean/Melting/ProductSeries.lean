import Melting.SmallFlow
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
open MeasureTheory Real Orientation
namespace Melting.Hot

variable {I : Type} [Fintype I]

lemma counting_pi (I : Type) [Fintype I] :
    Measure.pi (fun _ : I => (Measure.count : Measure Label)) =
      (Measure.count : Measure (I → Label)) := by
  apply Measure.ext_of_singleton
  intro z
  simp [Measure.pi_singleton]

lemma count_tsum {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] {f : X → ℂ} (hf : Summable f) :
    ∫ z, f z ∂Measure.count = ∑' z, f z := by
  have h : Integrable f Measure.count := integrable_count_iff.mpr hf.norm
  rw [integral_countable h]
  simp [measureReal_def]

lemma product_series (f : I → Label → ℂ) (h : ∀ i, Summable (f i)) :
    Summable (fun z : I → Label => ∏ i, f i (z i)) ∧
    (∑' z : I → Label, ∏ i, f i (z i)) = ∏ i, ∑' a, f i a := by
  have hi (i) : Integrable (f i) Measure.count := integrable_count_iff.mpr (h i).norm
  have ht := Integrable.fintype_prod (f := f) hi
  rw [counting_pi] at ht
  have hs := (integrable_count_iff.mp ht).of_norm
  refine ⟨hs,?_⟩
  rw [← count_tsum hs,← counting_pi,integral_fintype_prod_eq_prod f]
  exact Finset.prod_congr rfl fun i _ => count_tsum (h i)

@[simp] lemma phase_norm (t) : ‖unitPhase t‖ = 1 := by simp [unitPhase,Complex.norm_exp]
@[simp] lemma phase_zero : unitPhase 0 = 1 := by simp [unitPhase]
lemma phase_add (s t) : unitPhase (s+t) = unitPhase s * unitPhase t := by
  simp [unitPhase,mul_add,add_mul,Complex.exp_add]

def pairing (l : Label) (X : Offset) : ℝ :=
  l.1.1*X.1.1 + l.1.2*X.1.2 + l.2*X.2

def thetaBond (r : ℝ) (F X : Offset) :=
  (∑' n, direct r F.1.1 X.1.1 n) * (∑' n, direct r F.1.2 X.1.2 n) *
    (∑' n, direct r F.2 X.2 n)

lemma scalar_summable {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) (F x : ℝ) :
    Summable (fun n : ℤ => (coeff r F n : ℂ) * unitPhase (n*x)) := by
  have hs : Summable fun n : ℤ => exp (-‖n‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [Int.norm_eq_abs] using Real.summable_exp_neg_nat
  have ht := (hs.comp_injective
    (show Function.Injective fun n : ℤ => n - ⌊F⌋ from fun _ _ h => by simpa using h)).mul_left (exp 2)
  apply Summable.of_norm_bounded ht
  intro n
  simp only [Function.comp_apply,norm_mul,phase_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (show 0 < coeff r F n from exp_pos _),← exp_add,← sub_eq_add_neg]
  exact coeff_le hr hr' F n

theorem thetaBond_fourier {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) (F X : Offset) :
    thetaBond r F X = pref r ^ 3 *
      ∑' z, (threeCoeff r F z : ℂ) * unitPhase (pairing z X) := by
  let u := fun (a b : ℝ) (n : ℤ) => (coeff r a n : ℂ) * unitPhase (n*b)
  have h₁ := (scalar_summable hr hr' F.1.1 X.1.1).norm
  have h₂ := (scalar_summable hr hr' F.1.2 X.1.2).norm
  have h₃ := (scalar_summable hr hr' F.2 X.2).norm
  have he : (∑' z, (threeCoeff r F z : ℂ) * unitPhase (pairing z X)) =
      (∑' i, u F.1.1 X.1.1 i) * (∑' j, u F.1.2 X.1.2 j) * (∑' k, u F.2 X.2 k) := by
    unfold u
    rw [tsum_mul_tsum_of_summable_norm h₁ h₂,
      tsum_mul_tsum_of_summable_norm (summable_mul_of_summable_norm h₁ h₂).norm h₃]
    apply tsum_congr
    intro z
    simp only [threeCoeff,pairing,Complex.ofReal_mul,phase_add]; ring
  rw [he,thetaBond,periodize hr,periodize hr,periodize hr]
  unfold u; ring

lemma multi_phase (f : I → ℝ) :
    ∏ i, unitPhase (f i) = unitPhase (∑ i, f i) := by
  suffices ∀ D : Finset I, ∏ i ∈ D, unitPhase (f i) = unitPhase (∑ i ∈ D, f i) from this _
  intro D
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert i D hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,phase_add,ih]

def amplitude (r : ℝ) (F : I → Offset) (z : I → Label) :=
  ∏ i, threeCoeff r (F i) (z i)

lemma amplitude_nonneg (r : ℝ) (F : I → Offset) (z : I → Label) :
    0 ≤ amplitude r F z := Finset.prod_nonneg fun _ _ => by unfold threeCoeff coeff; positivity

lemma amplitude_summable {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) (F : I → Offset) :
    Summable (amplitude r F) := by
  have hi (i) : Integrable (threeCoeff r (F i)) Measure.count :=
    integrable_count_iff.mpr (coeff_summable hr hr' _).norm
  have ht := Integrable.fintype_prod (f := fun i => threeCoeff r (F i)) hi
  rw [counting_pi] at ht
  exact (integrable_count_iff.mp ht).of_norm

theorem product_fourier {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) (F X : I → Offset)
    (s : ℝ) :
    unitPhase s * (∏ i, thetaBond r (F i) (X i)) =
      (pref r ^ 3) ^ Fintype.card I * ∑' z, (amplitude r F z : ℂ) *
        unitPhase ((∑ i, pairing (z i) (X i)) + s) := by
  let f := fun i z => (threeCoeff r (F i) z : ℂ) * unitPhase (pairing z (X i))
  have h (i) : Summable (f i) := by
    apply Summable.of_norm_bounded (coeff_summable hr hr' (F i))
    intro z
    simp [f,abs_of_nonneg (show 0 ≤ threeCoeff r (F i) z by unfold threeCoeff coeff; positivity)]
  simp_rw [thetaBond_fourier hr hr']
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← (product_series f h).2,
    mul_left_comm,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro z
  unfold f amplitude
  rw [Finset.prod_mul_distrib,multi_phase,Complex.ofReal_prod,phase_add]
  ring

end Melting.Hot
