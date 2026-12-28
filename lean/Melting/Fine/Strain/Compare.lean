import Melting.Quadratic

/-! Ordering translated partition functions. With just one of two copies
translated, the sum and difference both carry the same translation. -/
noncomputable section
open MeasureTheory Function Real Orientation.Joint
namespace Melting.Fine.Strain
set_option linter.unusedSectionVars false

variable {G X : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] {Γ : AddSubgroup G}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

private lemma mixture {a : ℝ} (ha : 0 < a) {w f : G → ℝ}
    (hw : Integrable w μ) (hf : Measurable f) :
    let b := 1/(4*a)
    Integrable (fun t => exp (-b*t^2) * ∫ x, w x * cos (t * f x) ∂μ) ∧
    (∫ t, exp (-b*t^2) * (∫ x, w x * cos (t * f x) ∂μ)) =
      (∫ t : ℝ, exp (-b*t^2)) * ∫ x, w x * exp (-a * f x ^ 2) ∂μ := by
  intro b
  have hb : 0 < b := by unfold b; positivity
  let D := fun t x => exp (-b*t^2) * (w x * cos (t * f x))
  have hi : Integrable (uncurry D) (volume.prod μ) := by
    have hp : Integrable (fun p : ℝ × G => exp (-b*p.1^2) * w p.2) (volume.prod μ) := by
      simpa [bell] using (bell_integrable hb 0).mul_prod hw
    have he : uncurry D = fun p : ℝ × G =>
        exp (-b*p.1^2) * w p.2 * cos (p.1 * f p.2) := by
      funext p; simp [D,uncurry,mul_assoc]
    rw [he]
    refine hp.norm.mono' (hp.aestronglyMeasurable.mul
      (measurable_fst.mul (hf.comp measurable_snd)).cos.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  refine ⟨by simpa only [uncurry,D,integral_const_mul] using hi.integral_prod_left,?_⟩
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with x
  have hh := (bell_wave hb 0 (f x) 0).2
  rw [show -(f x ^ 2) / (4*b) = -a * f x ^ 2 by unfold b; field_simp] at hh
  dsimp only [D]
  simp only [bell,sub_zero,add_zero,cos_zero,mul_one,zero_mul,zero_add] at hh
  simp_rw [mul_left_comm (exp _) (w x),integral_const_mul]
  rw [hh]; ring

variable {T : G →+ X} {v : X}

private lemma qm (Q : QuadraticForm ℝ X) : Measurable Q := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm ℝ Q)
  let e := Q.isometryEquivWeightedSumSquares b hb
  have hc := e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have h (x) : Q x = ∑ i, Q (b i) * (e x i * e x i) := by
    rw [← e.map_app x,QuadraticMap.weightedSumSquares_apply]
    rfl
  rw [show (⇑Q) = _ from funext h]
  exact Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (((continuous_apply i).comp hc).measurable.mul
      ((continuous_apply i).comp hc).measurable)

def wt (T : G →+ X) (Q : QuadraticForm ℝ X) (v : X) (x : G) := exp (-Q (T x + v))

private lemma cos_int {w : G → ℝ} (hw : Integrable w μ) {f : G → ℝ} (hf : Measurable f) :
    Integrable (fun x => w x * cos (f x)) μ := by
  refine hw.norm.mono' (hw.aestronglyMeasurable.mul hf.cos.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul,Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

private theorem compare_cos (h : CellLaw μ Γ) (ht : Measurable T)
    (hz : ∀ m ∈ Γ, T m = 0) (Q : QuadraticForm ℝ X)
    (h₀ : Integrable (wt T Q 0) μ) (hv : Integrable (wt T Q v) μ)
    (L : X →+ ℝ) (hl : Measurable L) :
    (∫ x, wt T Q v x * cos (L (T x+v)) ∂μ) * (∫ x, wt T Q 0 x ∂μ) ≤
      (∫ x, wt T Q v x ∂μ) * ∫ x, wt T Q 0 x * cos (L (T x+0)) ∂μ := by
  let R := fun x => exp (-Q (T x+v)/2) * sin (L (T x+v)/2)
  have hr : Measurable R :=
    ((((qm Q).comp (ht.add measurable_const)).neg.div_const 2).exp).mul
      ((hl.comp (ht.add measurable_const)).div_const 2).sin
  have hg (m) (hm : m ∈ Γ) (x) : R (m+x) = R x := by simp [R,hz m hm]
  let A := fun (p : G × G) => wt T Q v p.1 * (wt T Q 0 p.2 * cos (L (T p.2+0)))
  let B := fun (p : G × G) => wt T Q v p.1 * cos (L (T p.1+v)) * wt T Q 0 p.2
  have ha : Integrable A (μ.prod μ) := hv.mul_prod
    (cos_int h₀ (hl.comp (ht.add measurable_const)))
  have hb : Integrable B (μ.prod μ) := (cos_int hv
    (hl.comp (ht.add measurable_const))).mul_prod h₀
  have he : (uncurry fun x y => R (x+y)*R (x-y)) = fun p => (A p - B p)/2 := by
    funext ⟨x,y⟩
    have hp : exp (-Q (T (x+y)+v)/2) * exp (-Q (T (x-y)+v)/2) =
        wt T Q v x * wt T Q 0 y := by
      simp only [wt,map_add,map_sub,add_zero,← exp_add]
      rw [add_right_comm,sub_add_eq_add_sub]
      congr 1
      obtain ⟨D,hD⟩ := Q.exists_companion
      rw [sub_eq_add_neg,hD (T x+v),hD (T x+v),Q.map_neg,map_neg]
      ring
    have hs := cos_sub_cos (L (T x+v)) (L (T y+0))
    simp only [uncurry,R,A,B]
    rw [mul_mul_mul_comm, hp,map_add T,map_sub T,add_right_comm (T x) (T y),
      sub_add_eq_add_sub,map_add L (T x+v),map_sub L (T x+v)]
    rw [add_zero] at hs ⊢
    linear_combination wt T Q v x * wt T Q 0 y / 2 * hs
  have hi : Integrable (uncurry fun x y => R (x+y)*R (x-y)) (μ.prod μ) := by
    rw [he]; exact (ha.sub hb).div_const _
  have hp := two_copy h R hr (fun m hm => hg _ (Γ.add_mem hm hm))
    (fun m hm x y => by rw [hg m hm,hg m hm]) hi
  rw [integral_integral hi] at hp
  change 0 ≤ ∫ z, (uncurry fun x y => R (x+y)*R (x-y)) z ∂μ.prod μ at hp
  rw [he,integral_div,integral_sub ha hb] at hp
  unfold A B at hp
  rw [integral_prod_mul (wt T Q v) (fun x => wt T Q 0 x * cos (L (T x + 0))),
    integral_prod_mul (fun x => wt T Q v x * cos (L (T x+v))) (wt T Q 0)] at hp
  linarith only [hp]

private theorem compare_one (h : CellLaw μ Γ) (ht : Measurable T)
    (hz : ∀ m ∈ Γ, T m = 0) (Q : QuadraticForm ℝ X)
    (h₀ : Integrable (wt T Q 0) μ) (hv : Integrable (wt T Q v) μ)
    (L : X →+ ℝ) (hl : Measurable L) :
    (∫ x, wt T Q v x * exp (-(L (T x+v))^2) ∂μ) * (∫ x, wt T Q 0 x ∂μ) ≤
      (∫ x, wt T Q v x ∂μ) * ∫ x, wt T Q 0 x * exp (-(L (T x+0))^2) ∂μ := by
  obtain ⟨hi,he⟩ := mixture one_pos hv (hl.comp (ht.add (measurable_const (a := v))))
  obtain ⟨hj,hf⟩ := mixture one_pos h₀ (hl.comp (ht.add (measurable_const (a := 0))))
  have hh := integral_mono (hi.mul_const (∫ x, wt T Q 0 x ∂μ))
    (hj.const_mul (∫ x, wt T Q v x ∂μ)) (fun t => by
      dsimp only
      rw [mul_assoc,mul_left_comm (∫ x, wt T Q v x ∂μ)]
      exact mul_le_mul_of_nonneg_left
        (compare_cos h ht hz Q h₀ hv (t • L) (measurable_const.mul hl)) (exp_nonneg _))
  rw [integral_mul_const,integral_const_mul,he,hf] at hh
  simp only [Function.comp_apply,Pi.add_apply,neg_mul,one_mul] at hh
  apply le_of_mul_le_mul_left _ (show 0 < ∫ t : ℝ, exp (-(1/(4*1))*t^2) by
    rw [integral_gaussian]; positivity)
  simp only [neg_mul]
  linarith only [hh]

def part (μ : Measure G) (T : G →+ X) (Q : QuadraticForm ℝ X) (v : X) :=
  ∫ x, wt T Q v x ∂μ

lemma part_pos [NeZero μ] (Q : QuadraticForm ℝ X) (hi : Integrable (wt T Q v) μ) :
    0 < part μ T Q v := by
  apply (integral_pos_iff_support_of_nonneg (f := wt T Q v) (fun _ => (exp_pos _).le) hi).mpr
  simp [Function.support,wt,exp_ne_zero,NeZero.ne μ]

lemma wt_mono (ht : Measurable T) {P Q : QuadraticForm ℝ X} (hle : ∀ x, P x ≤ Q x)
    (hi : Integrable (wt T P v) μ) : Integrable (wt T Q v) μ := by
  refine hi.mono' (((qm Q).comp
    (ht.add measurable_const)).neg.exp.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [wt,Real.norm_eq_abs,abs_of_pos (exp_pos _),wt,exp_le_exp]
  exact neg_le_neg (hle _)

theorem compare [NeZero μ] (h : CellLaw μ Γ) (ht : Measurable T)
    (hz : ∀ m ∈ Γ, T m = 0) (P Q : QuadraticForm ℝ X) (hle : ∀ x, P x ≤ Q x)
    (h₀ : Integrable (wt T P 0) μ) (hv : Integrable (wt T P v) μ) :
    part μ T Q v / part μ T Q 0 ≤ part μ T P v / part μ T P 0 := by
  classical
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let D := Q-P
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm ℝ D)
  let e := D.isometryEquivWeightedSumSquares b hb
  let L := fun i => √(D (b i)) • ((LinearMap.proj i).comp e.toLinearEquiv.toLinearMap)
  let A := fun S => P + ∑ i ∈ S, QuadraticMap.linMulLin (L i) (L i)
  have ha (S) (x) : A S x = P x + ∑ i ∈ S, L i x ^ 2 := by simp [A,pow_two]
  have hint (S) (u) (hi : Integrable (wt T P u) μ) : Integrable (wt T (A S) u) μ :=
    wt_mono ht (fun x => by
      rw [ha]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hi
  have eq : Q = A Finset.univ := by
    ext x
    rw [ha,← sub_eq_iff_eq_add',show Q x - P x = D x from rfl,← e.map_app x,
      QuadraticMap.weightedSumSquares_apply]
    apply Finset.sum_congr rfl
    intro i _
    change D (b i) * (e x i * e x i) = (√(D (b i)) * e x i)^2
    rw [mul_pow,sq_sqrt (show 0 ≤ D (b i) from sub_nonneg.mpr (hle _)),pow_two]
  rw [eq]
  suffices ∀ S, part μ T (A S) v / part μ T (A S) 0 ≤ part μ T P v / part μ T P 0 from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [A]
  | @insert i S hS ih =>
    apply le_trans _ ih
    rw [div_le_div_iff₀ (part_pos _ (hint _ _ h₀)) (part_pos _ (hint _ _ h₀))]
    have hw (u) (x) : wt T (A (insert i S)) u x =
        wt T (A S) u x * exp (-(L i (T x+u))^2) := by
      simp [wt,ha,hS,← exp_add]; ring_nf
    unfold part
    simp_rw [hw]
    exact compare_one h ht hz _ (hint _ _ h₀) (hint _ _ hv) (L i).toAddMonoidHom
      (L i).continuous_of_finiteDimensional.measurable

end Melting.Fine.Strain
