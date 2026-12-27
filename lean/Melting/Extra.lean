import Melting.FiberFields

noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Hot
variable {Λ : Region}

def treeTerm (w : Wind Λ) (t : Times Λ) :=
  ∑ i : ↥Λ, ((w i : ℝ) + (zeroExtend t i - zeroExtend t (i.val + a)))^2

def auxNorm (z : Extra Λ) := treeTerm z.1.2 z.2 +
  ∑ i, Orientation.sq (castQ z.1.1 i)
def auxWeight (β : ℝ) (z : Extra Λ) := exp (-β * auxNorm z)

lemma wind_tail (Λ : Region) :
    Integrable (fun w : Wind Λ => exp (-(∑ i, ‖w i‖))) Measure.count := by
  have h : (Measure.count : Measure (Wind Λ)) =
      Measure.pi (fun _ : ↥Λ => (Measure.count : Measure ℤ)) := by
    apply Measure.ext_of_singleton; intro m; simp [Measure.pi_singleton]
  have ha : Integrable (fun i : ℤ => exp (-‖i‖)) Measure.count := by
    rw [integrable_count_iff,summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [Real.norm_eq_abs,Int.norm_eq_abs,abs_of_pos,exp_pos] using
      Real.summable_exp_neg_nat
  rw [h]
  simp_rw [← sum_neg_distrib,exp_sum]
  exact Integrable.fintype_prod (f := fun _ => fun m => exp (-‖m‖)) (fun _ => ha)

private lemma one_axis {β : ℝ} (hb : 0 < β) (n : ℤ) (x : ℝ) (hx : |x| ≤ 1) :
    -β * ((n:ℝ) + x)^2 ≤ 1/β + 1 - ‖n‖ := by
  have he : |(n:ℝ)+x| - β*((n:ℝ)+x)^2 ≤ 1/β := by
    rw [le_div_iff₀ hb]
    nlinarith only [sq_nonneg (β * |(n:ℝ)+x| - 1/2),
      congrArg (fun y => β^2 * y) (sq_abs ((n:ℝ)+x))]
  rw [Int.norm_eq_abs]
  have ht : |(n:ℝ)| ≤ |(n:ℝ)+x| + |x| := by simpa using abs_sub ((n:ℝ)+x) x
  linarith

lemma aux_bound {β : ℝ} (hb : 0 < β) (z : Extra Λ) (hz : z.2 ∈ timeCell Λ) :
    auxWeight β z ≤
      exp ((Fintype.card ↥Λ + 2 * (Fintype.card ↥(faces Λ) : ℝ)) * (1/β+1)) *
      (exp (-(∑ i, taxicab (z.1.1 i))) * exp (-(∑ i, ‖z.1.2 i‖))) := by
  have ht (x : T) : 0 ≤ zeroExtend z.2 x ∧ zeroExtend z.2 x ≤ 1 := by
    unfold zeroExtend
    split
    next h =>
      have hh := hz ⟨x,h⟩ (Set.mem_univ _)
      exact ⟨hh.1,hh.2.le⟩
    · simp
  have h₁ := sum_le_sum (s := univ) fun i : ↥Λ => fun _ =>
    one_axis hb (z.1.2 i) (zeroExtend z.2 i.val - zeroExtend z.2 (i.val+a))
      (abs_le.mpr (by constructor <;> linarith [ht i,ht (i.val+a)]))
  have h₂ := sum_le_sum (s := univ) fun i : ↥(faces Λ) => fun _ =>
    show -β * Orientation.sq (castQ z.1.1 i) ≤ 2*(1/β+1) - taxicab (z.1.1 i) by
      have hu := one_axis hb (z.1.1 i).1 0 (by simp)
      have hv := one_axis hb (z.1.1 i).2 0 (by simp)
      simp only [add_zero] at hu hv
      unfold castQ castT Orientation.sq dot taxicab
      linarith only [hu,hv]
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h₁ h₂
  rw [auxWeight,← exp_add,← exp_add,exp_le_exp]
  unfold auxNorm treeTerm
  linarith only [h₁,h₂]

theorem aux_mass {β : ℝ} (hb : 0 < β) (Λ : Region) :
    0 < ∫ z, auxWeight β z ∂extraRef Λ := by
  have hi := (productTail ↥(faces Λ)).mul_prod (wind_tail Λ)
  rw [counts] at hi
  have hc : Measurable (auxWeight β : Extra Λ → ℝ) := by
    apply measurable_from_prod_countable_right
    intro n
    have he (x : T) : Measurable (fun t : Times Λ => zeroExtend t x) := by
      unfold zeroExtend; split <;> fun_prop
    have ht : Measurable (treeTerm n.2) := by
      unfold treeTerm
      refine Finset.measurable_fun_sum _ (fun i _ => ?_)
      exact ((he i.val).sub (he (i.val+a)) |>.const_add (n.2 i : ℝ)).pow_const 2
    exact ((ht.add_const (∑ i, Orientation.sq (castQ n.1 i))).const_mul (-β)).exp
  have hmem : ∀ᵐ z ∂extraRef Λ, z.2 ∈ timeCell Λ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (time_meas Λ))
  have ht : Integrable (auxWeight β) (extraRef Λ) := by
    apply ((hi.comp_fst (ticks Λ)).const_mul
      (exp ((Fintype.card ↥Λ + 2 * (Fintype.card ↥(faces Λ) : ℝ)) * (1/β+1)))).mono'
      hc.aestronglyMeasurable
    filter_upwards [hmem] with z hz
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < auxWeight β z from exp_pos _)]
    exact aux_bound hb z hz
  apply (integral_pos_iff_support_of_nonneg (f := auxWeight β) (fun _ => exp_nonneg _) ht).mpr
  apply lt_of_lt_of_le (b := extraRef Λ ({0} ×ˢ Set.univ))
  · simp [extraRef,Measure.prod_prod]
  exact measure_mono (fun z _ => (exp_pos _).ne')

end Melting.Hot
