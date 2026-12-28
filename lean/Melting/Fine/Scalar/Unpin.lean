import Melting.Fine.Scalar.Precision
import Orientation.Joint.Gaussian

/-! Decrease the precision by successively integrating a scalar
Gaussian in the translated partition function. The Fourier multiplier
is expressed using just the two endpoint quadratic forms. -/
noncomputable section
open Real MeasureTheory Finset Orientation.Joint
namespace Melting.Fine.Scalar
open Strain

variable {X G J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [AddCommGroup G] [MeasurableSpace G]
  {μ : Measure G} [SFinite μ] {T : G →+ X} {P Q : QuadraticForm ℝ X}

def Z (a : ℝ) := ∫ t : ℝ, exp (-a*t^2)

lemma Z_pos {a : ℝ} (ha : 0 < a) : 0 < Z a := by rw [Z,integral_gaussian]; positivity

omit [MeasurableSpace X] [BorelSpace X] in
lemma square_int (hp : P.PosDef) {L : X →ₗ[ℝ] ℝ}
    (he : ∀ x, Q x = P x + L x ^ 2) (x : X) :
    let a := (1+2*variance hp L)/4
    let b := ((1+2*variance hp L)/2)^2
    let f := fun t : ℝ => exp (-a*t^2) * exp (-Q (x+t • inverse hp L))
    Integrable f ∧ (∫ t, f t) = exp (-P x)*Z b := by
  intro a b f
  have hd : 0 < 1+2*variance hp L := by linarith [variance_nn hp L]
  have hb : 0 < b := by unfold b; positivity
  let d := 2*L x / (1+2*variance hp L)
  have hf : f = fun t => exp (-P x)*exp (-b*(t+d)^2) := by
    funext t
    unfold f a b d
    rw [← exp_add,← exp_add]
    exact congrArg exp (by linarith only [complete hp he x t])
  rw [hf,integral_const_mul,integral_add_right_eq_self (fun t : ℝ => exp (-b*t^2)) d]
  exact ⟨((integrable_exp_neg_mul_sq hb).comp_add_right d).const_mul _,rfl⟩

lemma part_int (ht : Measurable T) (hp : P.PosDef) {L : X →ₗ[ℝ] ℝ}
    (he : ∀ x, Q x = P x + L x ^ 2) (v : X) (hi : Integrable (wt T P v) μ) :
    let a := (1+2*variance hp L)/4
    let b := ((1+2*variance hp L)/2)^2
    (∫ t : ℝ, exp (-a*t^2) * part μ T Q (v+t • inverse hp L)) = part μ T P v * Z b := by
  intro a b
  let f := fun x t => exp (-a*t^2)*wt T Q (v+t • inverse hp L) x
  have hm : Measurable (Function.uncurry f) := by
    obtain ⟨M,hM⟩ := squares_repr 0 Q (fun x => by
      rw [he]; exact add_nonneg (hp.nonneg x) (sq_nonneg _))
    have hq : Measurable Q := by
      have hv (x) : Q x = ∑ i, M i x * M i x := by rw [hM]; simp
      rw [show ⇑Q = _ from funext hv]
      exact measurable_fun_sum _ fun i _ => (M i).continuous_of_finiteDimensional.measurable.mul
        (M i).continuous_of_finiteDimensional.measurable
    have hv : Measurable (fun p : G × ℝ => T p.1 + (v+p.2 • inverse hp L)) := by fun_prop
    exact (show Measurable (fun p : G × ℝ => exp (-a*p.2^2)) by fun_prop).mul (hq.comp hv).neg.exp
  have hf (x) : Integrable (f x) ∧ (∫ t, f x t) = wt T P v x * Z b := by
    simpa only [f,wt,add_assoc] using square_int hp he (T x+v)
  have hz : Integrable (Function.uncurry f) (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun x => (hf x).1,?_⟩
    have hh (x t) : ‖Function.uncurry f (x,t)‖ = f x t :=
      (Real.norm_eq_abs _).trans (abs_of_pos (mul_pos (exp_pos _) (exp_pos _)))
    simp_rw [hh,fun x => (hf x).2]
    exact hi.mul_const _
  have h := integral_integral_swap hz
  simp_rw [fun x => (hf x).2,integral_mul_const] at h
  simpa only [f,integral_const_mul,part] using h.symm

def waves (d : J → ℝ) (F : J → X →ₗ[ℝ] ℝ) (x : X) := ∑' j, d j * cos (F j x)

variable [Countable J]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
lemma wave_int {a : ℝ} (ha : 0 < a) {d : J → ℝ} (hd : Summable d)
    (F : J → X →ₗ[ℝ] ℝ) (x y : X) :
    (∫ t : ℝ, exp (-a*t^2) * waves d F (x+t • y)) =
      Z a * waves (fun j => d j * exp (-(F j y)^2/(4*a))) F x := by
  let f := fun (j : J) (t : ℝ) => exp (-a*t^2)*(d j * cos (F j (x+t • y)))
  have he (j : J) : Integrable (f j) ∧ (∫ t, f j t) =
      Z a * (d j * exp (-(F j y)^2/(4*a)) * cos (F j x)) := by
    have h := bell_wave ha 0 (F j y) (F j x)
    simp only [bell,sub_zero,zero_mul,add_zero] at h
    have ht : f j = fun t : ℝ => d j * (exp (-a*t^2)*cos (F j x+t*F j y)) := by
      funext t; simp [f,mul_left_comm]
    rw [ht,integral_const_mul,h.2,Z]
    exact ⟨h.1.const_mul _,by ring⟩
  have hs : Summable fun j => ∫ t, ‖f j t‖ := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      _ (hd.norm.mul_left (Z a))
    intro j
    rw [Z,← integral_mul_const]
    apply integral_mono (he j).1.norm ((integrable_exp_neg_mul_sq ha).mul_const _)
    intro t
    dsimp only [f]
    rw [norm_mul,norm_mul,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _),Real.norm_eq_abs (cos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _))
      (exp_nonneg _)
  unfold waves
  simp_rw [← tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm (fun j => (he j).1) hs).symm.trans
    (tsum_congr fun j => (he j).2)

def damping (hp : P.PosDef) (hq : Q.PosDef) (F : X →ₗ[ℝ] ℝ) :=
  exp (-(variance hp F - variance hq F)/2)

def expansion (μ : Measure G) (T : G →+ X) (P : QuadraticForm ℝ X)
    (d : J → ℝ) (F : J → X →ₗ[ℝ] ℝ) :=
  ∃ b : ℝ, 0 < b ∧ ∀ v, part μ T P v = b * waves d F v

lemma unpin_one (ht : Measurable T) (hp : P.PosDef) (hq : Q.PosDef) {L : X →ₗ[ℝ] ℝ}
    (he : ∀ x, Q x = P x + L x ^ 2) (hi : ∀ v, Integrable (wt T P v) μ)
    {d : J → ℝ} (hd : Summable d) {F : J → X →ₗ[ℝ] ℝ} (hw : expansion μ T Q d F) :
    expansion μ T P (fun j => d j * damping hp hq (F j)) F := by
  obtain ⟨c,hc,hw⟩ := hw
  let a := (1+2*variance hp L)/4
  let b := ((1+2*variance hp L)/2)^2
  have hh : 0 < 1+2*variance hp L := by linarith [variance_nn hp L]
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨c*Z a / Z b,div_pos (mul_pos hc (Z_pos ha)) (Z_pos hb),?_⟩
  intro v
  have h : (∫ t : ℝ, exp (-a*t^2) * part μ T Q (v+t • inverse hp L)) =
      part μ T P v * Z b := part_int ht hp he v (hi v)
  simp_rw [hw,mul_left_comm (exp _) c] at h
  rw [integral_const_mul,wave_int ha hd] at h
  have hd' (j) : damping hp hq (F j) = exp (-(F j (inverse hp L))^2/(4*a)) := by
    rw [damping,change_variance hp hq he]
    unfold a
    congr 1; ring_nf
  simp_rw [hd']
  rw [div_mul_eq_mul_div,eq_div_iff (Z_pos hb).ne',← h,mul_assoc]

omit [MeasurableSpace X] [BorelSpace X] in
lemma variance_mono (hp : P.PosDef) (hq : Q.PosDef) (hle : ∀ x, P x ≤ Q x)
    (F : X →ₗ[ℝ] ℝ) : variance hq F ≤ variance hp F := by
  let x := inverse hp F
  let y := inverse hq F
  have hh := inverse_eq hp F (-y)
  rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,map_neg F,P.map_neg] at hh
  have hv := variance_eq hp F
  have hw := variance_eq hq F
  change F x = 2 * P x at hv
  change F y = 2 * Q y at hw
  change F y ≤ F x
  change P (x + -y) - P x - P y = -F y at hh
  linarith only [hv,hw,hh,hp.nonneg (x + -y),hle y]

theorem unpin [MeasurableAdd₂ G] [MeasurableNeg G] (ht : Measurable T) (hp : P.PosDef) (hq : Q.PosDef)
    (hle : ∀ x, P x ≤ Q x) (hi : ∀ v, Integrable (wt T P v) μ)
    {d : J → ℝ} (hd : Summable d) {F : J → X →ₗ[ℝ] ℝ} (hw : expansion μ T Q d F) :
    expansion μ T P (fun j => d j * damping hp hq (F j)) F := by
  classical
  obtain ⟨L,he⟩ := squares_repr P Q hle
  let A := fun S => P + ∑ i ∈ S, QuadraticMap.linMulLin (L i) (L i)
  have ha (S) (x) : A S x = P x + ∑ i ∈ S, L i x ^ 2 := by simp [A,pow_two]
  have h₁ (S) (x) : P x ≤ A S x := by rw [ha]; exact le_add_of_nonneg_right (by positivity)
  have h₂ (S) (x) : A S x ≤ Q x := by
    rw [he]; change A S x ≤ A univ x
    rw [ha,ha]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
  have hpos (S) : (A S).PosDef := fun x hx => (hp x hx).trans_le (h₁ S x)
  have hs (S) : Summable fun j => d j * damping (hpos S) hq (F j) := by
    apply Summable.of_norm_bounded hd.norm
    intro j
    rw [norm_mul,damping,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _)]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact exp_le_one_iff.mpr (by linarith [variance_mono (hpos S) hq (h₂ S) (F j)])
  have hh (S) : expansion μ T (A (univ \ S))
      (fun j => d j * damping (hpos (univ \ S)) hq (F j)) F := by
    induction S using Finset.induction_on with
    | empty =>
      have he' : A (univ \ ∅) = Q := by rw [sdiff_empty]; exact he.symm
      simp only [damping,he',sub_self,neg_zero,zero_div,exp_zero,mul_one]
      exact hw
    | @insert i S hnot ih =>
      let D := univ \ insert i S
      have hd' : univ \ S = insert i D := by
        ext j; by_cases h : j = i <;> simp [D,h,hnot]
      have he' (x) : A (univ \ S) x = A D x + L i x ^ 2 := by
        rw [hd',ha,ha,sum_insert (by simp [D])]
        ring
      have hu := unpin_one ht (hpos D) (hpos _) he'
        (fun v => wt_mono ht (h₁ D) (hi v)) (hs _) ih
      have ht' (j) : d j * damping (hpos (univ \ S)) hq (F j) *
          damping (hpos D) (hpos (univ \ S)) (F j) = d j * damping (hpos D) hq (F j) := by
        rw [mul_assoc,damping,damping,damping,← exp_add]; congr 2; ring
      simp_rw [ht'] at hu
      exact hu
  have he' : A (univ \ univ) = P := by simp [A]
  simpa only [he'] using hh univ

end Melting.Fine.Scalar
