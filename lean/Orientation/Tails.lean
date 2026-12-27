import Orientation.Statement
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Summability over the entire slip space and elementary facts about the reference measure. -/
noncomputable section
open MeasureTheory Real
namespace Orientation

private lemma axisTail : Summable fun m : ℤ => exp (-‖m‖) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [Int.norm_eq_abs] using Real.summable_exp_neg_nat

def taxicab (m : T) := ‖m.1‖ + ‖m.2‖

lemma latticeTail : Integrable (fun m : T => exp (-taxicab m)) Measure.count := by
  rw [integrable_count_iff]
  have h : 0 ≤ fun m : ℤ => exp (-‖m‖) := fun _ => exp_nonneg _
  simpa [taxicab,Real.norm_eq_abs,abs_of_pos,exp_pos,neg_add,exp_add,mul_comm] using
    axisTail.mul_of_nonneg axisTail h h

lemma productTail (ι : Type) [Fintype ι] :
    Integrable (fun m : ι → T => exp (-(∑ i, taxicab (m i)))) Measure.count := by
  have h : (Measure.count : Measure (ι → T)) =
      Measure.pi (fun _ : ι => (Measure.count : Measure T)) := by
    apply Measure.ext_of_singleton
    intro m
    simp [Measure.pi_singleton]
  rw [h]
  simp_rw [← Finset.sum_neg_distrib,Real.exp_sum]
  exact Integrable.fintype_prod (f := fun _ => fun m => exp (-taxicab m)) fun _ => latticeTail

lemma taxicab_sum (ι : Type) [Fintype ι] (m : ι → T) :
    ∑ i, taxicab (m i) ≤ (2 * Fintype.card ι : ℝ) * ‖m‖ := by
  calc
    _ ≤ ∑ _i : ι, 2 * ‖m‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hi := norm_le_pi_norm m i
      rw [Prod.norm_def,max_le_iff] at hi
      unfold taxicab
      linarith [hi.1,hi.2]
    _ = _ := by simp; ring

private lemma completeSq (r c d : ℝ) (hc : 0 < c) :
    d * r - c * r^2 ≤ d^2 / (4*c) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (d - 2*c*r)]

/-- A shifted quadratic bound with any polynomial and linear exponential tilt. -/
theorem slipTail (ι : Type) [Fintype ι] (c K L : ℝ) (hc : 0 < c) (n : ℕ) :
    Integrable (fun m : ι → T => exp (K + L * ‖m‖ - c * ‖m‖^2) * (1 + ‖m‖)^n)
      Measure.count := by
  let d : ℝ := L + n + 2 * Fintype.card ι
  refine ((productTail ι).const_mul (exp (K+d^2/(4*c)))).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun m => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h : 1 + ‖m‖ ≤ exp ‖m‖ := by simpa [add_comm] using Real.add_one_le_exp ‖m‖
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h n)
    (exp_nonneg _))
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  have h' := completeSq ‖m‖ c d hc
  dsimp [d] at *
  linarith [taxicab_sum ι m]

lemma cell_pi (Λ : Region) : cell Λ = Set.univ.pi fun _ : ↥Λ => unitCell := by
  ext z
  simp [cell,Set.mem_pi]

lemma cell_measurable (Λ : Region) : MeasurableSet (cell Λ) := by
  rw [cell_pi]
  exact MeasurableSet.pi (Set.countable_univ) fun _ _ => measurableSet_Ico.prod measurableSet_Ico

lemma volume_cell (Λ : Region) : volume (cell Λ) = 1 := by
  rw [cell_pi,volume_pi_pi]
  have hv : volume unitCell = 1 := by
    change (volume.prod volume) (Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1) = 1
    simp [Measure.prod_prod,Real.volume_Ico]
  simp [hv]

instance cell_finite (Λ : Region) : IsFiniteMeasure (volume.restrict (cell Λ)) :=
  ⟨by simp [volume_cell]⟩

lemma ae_cell (Λ : Region) : ∀ᵐ p ∂reference Λ, p.2 ∈ cell Λ :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cell_measurable Λ))

lemma slice_mass (Λ : Region) (m : Slip Λ) :
    reference Λ ({m} ×ˢ Set.univ) = 1 := by
  simp [reference,Measure.prod_prod,volume_cell]

end Orientation
