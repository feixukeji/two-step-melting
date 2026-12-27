import Melting.Penalty

noncomputable section
open MeasureTheory Real
namespace Melting

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] {Γ : AddSubgroup G}
  {q : G → ℝ} {F : G →+ ℝ} {ι : Type}

def squares (S : Finset ι) (L : ι → G →+ ℝ) (x : G) := ∑ i ∈ S, L i x ^ 2

structure Rows (Γ : AddSubgroup G) (L : ι → G →+ ℝ) : Prop where
  meas : ∀ i, Measurable (L i)
  zero : ∀ i, ∀ m ∈ Γ, L i m = 0

set_option linter.unusedSectionVars false
variable {L : ι → G →+ ℝ}

lemma squares_nonneg (S : Finset ι) (L : ι → G →+ ℝ) (x) : 0 ≤ squares S L x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma squares_par (S : Finset ι) (L : ι → G →+ ℝ) (x y : G) :
    squares S L (x+y) + squares S L (x-y) = 2*squares S L x + 2*squares S L y := by
  unfold squares
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add,map_sub]; ring

lemma Rows.gauge (hl : Rows Γ L) (S : Finset ι) (m) (hm : m ∈ Γ) (x : G) :
    squares S L (m+x) = squares S L x := by
  simp [squares,map_add,fun i => hl.zero i m hm]

lemma Rows.measurable (hl : Rows Γ L) (S : Finset ι) : Measurable (squares S L) :=
  Finset.measurable_fun_sum _ (fun i _ => (hl.meas i).pow_const _)

lemma Rows.law (hl : Rows Γ L) (S : Finset ι) (a : ℝ)
    (hi : Integrable (gauss fun x => a * squares S L x) μ) :
    QuadraticLaw μ Γ (fun x => a * squares S L x) := by
  refine ⟨measurable_const.mul (hl.measurable S),fun x y => ?_,
    fun m hm x => by rw [hl.gauge S m hm],hi⟩
  rw [← mul_add,squares_par]; ring

lemma gauss_pos [NeZero μ] (hq : QuadraticLaw μ Γ q) : 0 < ∫ x, gauss q x ∂μ := by
  unfold gauss
  rw [integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hq.integrable]
  simp [Function.support,exp_ne_zero,NeZero.ne μ]

lemma Improves.trans {u v w : G → ℝ} (hu : 0 ≤ ∫ x, u x ∂μ) (hv : 0 < ∫ x, v x ∂μ)
    (hw : 0 ≤ ∫ x, w x ∂μ) (a : Improves μ F u v) (b : Improves μ F v w) :
    Improves μ F u w := by
  unfold Improves at *
  apply le_of_mul_le_mul_left _ hv
  linarith only [mul_le_mul_of_nonneg_right a hw,mul_le_mul_of_nonneg_left b hu]

lemma extra_law (hq : QuadraticLaw μ Γ q) (hl : Rows Γ L) (S : Finset ι)
    {a : ℝ} (ha : 0 < a) :
    QuadraticLaw μ Γ (fun x => q x + a * squares S L x) := by
  have hm := hq.meas.add ((measurable_const (a := a)).mul (hl.measurable S))
  refine ⟨hm,?_,fun m hm x => by rw [hq.gauge m hm,hl.gauge S m hm],?_⟩
  · intro x y
    linarith only [hq.par x y,congrArg (fun z => a*z) (squares_par S L x y)]
  · apply hq.integrable.mono' hm.neg.exp.aestronglyMeasurable
    filter_upwards with x
    unfold gauss
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
    exact neg_le_neg (le_add_of_nonneg_right (mul_nonneg ha.le (squares_nonneg S L x)))

theorem add_squares [NeZero μ] (h : CellLaw μ Γ) (hq : QuadraticLaw μ Γ q)
    (hf : Character Γ F) (hl : Rows Γ L) (S : Finset ι) {a : ℝ} (ha : 0 < a) :
    Improves μ F (gauss q) (gauss fun x => q x + a * squares S L x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [squares,Finset.sum_empty,mul_zero,add_zero,Improves]
    exact (mul_comm _ _).le
  | @insert i S hi ih =>
    have hs := extra_law hq hl S ha
    have hi' := add_square h hs hf (hl.meas i) (hl.zero i) ha
    have he : (fun x => q x + a * squares (insert i S) L x) =
        fun x => q x + a * squares S L x + a * L i x ^ 2 := by
      funext x; simp [squares,hi]; ring
    rw [he]
    exact Improves.trans (gauss_pos hq).le (gauss_pos hs)
      (integral_nonneg (fun _ => (exp_pos _).le)) ih hi'

theorem increase [NeZero μ] (h : CellLaw μ Γ) (hf : Character Γ F) (hl : Rows Γ L)
    (S : Finset ι) {a b : ℝ} (hab : a ≤ b)
    (hi : Integrable (gauss fun x => a * squares S L x) μ) :
    Improves μ F (gauss fun x => a * squares S L x) (gauss fun x => b * squares S L x) := by
  rcases hab.eq_or_lt with h₀|h₀
  · subst b; unfold Improves; exact (mul_comm _ _).le
  have he := add_squares h (hl.law S a hi) hf hl S (sub_pos.mpr h₀)
  simpa only [sub_mul,add_sub_cancel] using he

end Melting
