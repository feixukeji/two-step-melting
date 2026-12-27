import Melting.Upper.ProductLaw
import Melting.Upper.ShiftCriterion

/-! Charge coordinates with one eliminated entry per coarse face. -/
noncomputable section
open Orientation MeasureTheory Real Finset
namespace Melting.Upper.Block

def fiber {n : ℕ} (p : T → ℝ) (b : T) (x : Fin n → T) :=
  p (b - ∑ i, x i) * ∏ i, p (x i)

lemma count_eq {I : Type} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {f : I → ℝ} (hi : Integrable f Measure.count) : (∫ x, f x ∂Measure.count) = ∑' x, f x := by
  rw [integral_countable hi]
  simp [Measure.real]

lemma count_pi {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (I : Type) [Fintype I] : (Measure.count : Measure (I → A)) =
      Measure.pi (fun _ : I => (Measure.count : Measure A)) := by
  apply Measure.ext_of_singleton
  intro x; simp [Measure.pi_singleton]

lemma independent {I A : Type} [Fintype I] [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] {p : I → A → ℝ} (hi : ∀ i, Integrable (p i) Measure.count) :
    Integrable (fun x : I → A => ∏ i, p i (x i)) Measure.count := by
  rw [count_pi I]
  exact Integrable.fintype_prod hi

lemma summable_weight {κ : ℝ} (hk : 0 < κ) : Summable (weight κ 0) := by
  apply (massBound_sum (1/κ)).summable.of_nonneg_of_le (fun _ => exp_nonneg _)
  intro i
  change weight κ 0 i ≤ exp (1/κ - taxicab i)
  rw [weight,logWeight,show dot 0 (vec i) = 0 by simp [dot],zero_sub,exp_le_exp,lat_sq]
  have he := metric_lower i
  simp only [vec,metricSq] at he
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg κ),sq_nonneg (κ*taxicab i-2)]

lemma weight_small (κ : ℝ) (hk : 0 < κ) (i : T) : weight κ 0 i ≤ 1 := by
  rw [weight,exp_le_one_iff,logWeight,show dot 0 (vec i) = 0 by simp [dot]]
  exact sub_nonpos.mpr (mul_nonneg hk.le (sq_nonneg' _))

lemma fiber_int {p : T → ℝ} (hi : Summable p) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i, p i ≤ 1) (b : T) (n : ℕ) :
    Integrable (fiber (n := n) p b) Measure.count := by
  have hs : Integrable p Measure.count := integrable_count_iff.mpr hi.norm
  have ht := independent (I := Fin n) (p := fun _ => p) (fun _ => hs)
  refine ht.mono' (measurable_of_countable _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hm : 0 ≤ ∏ i, p (x i) := prod_nonneg fun _ _ => hp _
  rw [fiber,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp _) hm)]
  exact mul_le_of_le_one_left hm (hu _)

lemma fiber_conv {p : T → ℝ} (hi : Summable p) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i, p i ≤ 1) (b : T) (n : ℕ) :
    (∑' x : Fin n → T, fiber p b x) = conv p (n+1) b := by
  induction n generalizing b with
  | zero =>
    simp [fiber,conv,sub_eq_zero]
  | succ n ih =>
    let e : T × (Fin n → T) ≃ (Fin (n+1) → T) := Fin.consEquiv (fun _ => T)
    have hs : Summable (fiber (n := n+1) p b) :=
      (integrable_count_iff.mp (fiber_int hi hp hu b (n+1))).of_norm
    rw [← e.tsum_eq]
    have ht := e.summable_iff.mpr hs
    rw [show (∑' x, fiber p b (e x)) = ∑' x, ∑' y, fiber p b (e (x,y)) from ht.tsum_prod,conv]
    apply tsum_congr
    intro i
    rw [← ih,← tsum_mul_left]
    apply tsum_congr
    intro y
    simp [fiber,e,Fin.sum_univ_succ,Fin.prod_univ_succ,sub_sub]
    ring

def faceCost {n : ℕ} (b : T) (x : Fin n → T) :=
  Orientation.sq (lat (b-∑ i, x i)) + ∑ i, Orientation.sq (lat (x i))

lemma exp_face {n : ℕ} (κ : ℝ) (b : T) (x : Fin n → T) :
    exp (-κ * faceCost b x) = fiber (weight κ 0) b x := by
  have he (i : T) : weight κ 0 i = exp (-κ*Orientation.sq (lat i)) := by
    simp [weight,logWeight,dot]
  rw [faceCost,mul_add,mul_sum,exp_add,exp_sum,fiber]
  simp_rw [he]

lemma sum_face {κ : ℝ} (hk : 0 < κ) (b : T) (n : ℕ) :
    (∫ x : Fin n → T, exp (-κ*faceCost b x) ∂Measure.count) =
      normalizer κ 0 ^ (n+1) * W κ (n+1) b := by
  have hi := summable_weight hk
  have hp (i) : 0 ≤ weight κ 0 i := exp_nonneg _
  have hu := weight_small κ hk
  have hz : 0 < normalizer κ 0 :=
    (exp_pos _).trans_le (hi.le_tsum 0 (fun i _ => hp i))
  have hn : HasSum (law κ 0) 1 := by
    have hh := hi.hasSum.div_const (normalizer κ 0)
    change HasSum _ (normalizer κ 0 / normalizer κ 0) at hh
    rw [div_self hz.ne'] at hh
    exact hh
  have hl (i) : 0 ≤ law κ 0 i := div_nonneg (hp _) hz.le
  have hh (i) : law κ 0 i ≤ 1 := by
    have h := hn.summable.le_tsum i (fun j _ => hl j)
    rwa [hn.tsum_eq] at h
  simp_rw [exp_face]
  rw [count_eq (fiber_int hi hp hu _ _),W,← fiber_conv hn.summable hl hh,← tsum_mul_left]
  apply tsum_congr
  intro x
  simp only [fiber,law,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,pow_succ]
  field_simp

end Melting.Upper.Block
