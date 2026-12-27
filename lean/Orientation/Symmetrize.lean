import Orientation.Activity
import Mathlib.Tactic.LinearCombination

/-! A two-point alternative to differentiating log factors and applying Jensen.
Use the symmetry of the joint Fourier variables, keeping the expansion fixed. -/
noncomputable section
open Real
namespace Orientation

lemma factor_pair_identity (z x d : ℝ) :
    factor z (x+d) * factor z (x-d) =
      factor z x ^ 2 - 2*(z*cos x)*(1-cos d) - z^2 * sin d ^ 2 := by
  simp only [factor,cos_add,cos_sub]
  linear_combination (z^2 * cos x ^ 2) * sin_sq_add_cos_sq d -
    (z^2 * sin d ^ 2) * sin_sq_add_cos_sq x

lemma factor_pair {z : ℝ} (hz : |z| ≤ 1/4) (x d : ℝ) :
    factor z x ^ 2 ≤ exp (3*|z| * d^2) * (factor z (x+d) * factor z (x-d)) := by
  have hp := factor_pos hz (x+d)
  have hm := factor_pos hz (x-d)
  have hprod := mul_le_mul hp hm (by norm_num) (by linarith)
  have h₁ : z*cos x ≤ |z| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  have h₂ : 1 - cos d ≤ d^2/2 := by linarith [one_sub_sq_div_two_le_cos (x := d)]
  have h₃ : z ^ 2 ≤ |z|/4 := by nlinarith [mul_le_mul_of_nonneg_left hz (abs_nonneg z),sq_abs z]
  have h₄ : 2*(z*cos x)*(1-cos d) ≤ |z| * d^2 := by
    linarith only [mul_le_mul h₁ h₂ (sub_nonneg.mpr (cos_le_one d)) (abs_nonneg z)]
  have h₅ := mul_le_mul h₃ (Real.sin_sq_le_sq (x := d)) (sq_nonneg _) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith [hprod]))
  linarith only [factor_pair_identity z x d,h₄,h₅,
    mul_le_mul_of_nonneg_left hprod (show 0 ≤ |z| * d^2 by positivity),
    show 0 ≤ |z| * d^2 by positivity]

theorem symmetric_product {ι : Type} (D : Finset ι) (z x δ : ι → ℝ)
    (hz : ∀ i ∈ D, |z i| ≤ 1/4) (l r : ℝ) :
    exp (-r - 3/2 * ∑ i ∈ D, |z i| * δ i ^ 2) * (∏ i ∈ D, factor (z i) (x i)) ≤
      (exp (l-r) * (∏ i ∈ D, factor (z i) (x i + δ i)) +
       exp (-l-r) * (∏ i ∈ D, factor (z i) (-x i + δ i))) / 2 := by
  have h (t : ι → ℝ) : 0 ≤ ∏ i ∈ D, factor (z i) (t i) :=
    Finset.prod_nonneg fun i hi => le_trans (by norm_num) (factor_pos (hz i hi) _)
  have he (i : ι) : factor (z i) (-x i + δ i) = factor (z i) (x i - δ i) := by
    rw [show -x i + δ i = -(x i - δ i) by ring]
    simp only [factor,cos_neg]
  simp_rw [he]
  let P := ∏ i ∈ D, factor (z i) (x i)
  let A := ∏ i ∈ D, factor (z i) (x i + δ i)
  let B := ∏ i ∈ D, factor (z i) (x i - δ i)
  let Q := ∑ i ∈ D, |z i| * δ i ^ 2
  have hu : P ^ 2 ≤ exp (3*Q) * (A*B) := by
    unfold Q P A B
    rw [Finset.mul_sum, exp_sum,← Finset.prod_pow,← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) ?_
    intro i hi
    rw [← mul_assoc (3:ℝ)]
    exact factor_pair (hz i hi) _ _
  have ha : 0 ≤ A := h (fun i => x i + δ i)
  have hb : 0 ≤ B := h (fun i => x i - δ i)
  change exp (-r - 3/2 * Q) * P ≤ (exp (l-r) * A + exp (-l-r) * B) / 2
  apply (sq_le_sq₀ (mul_nonneg (exp_nonneg _) (h x)) (by positivity)).mp
  calc
    _ = exp (-r - 3/2 * Q)^2 * P^2 := mul_pow _ _ _
    _ ≤ exp (-r - 3/2 * Q)^2 * (exp (3*Q) * (A*B)) :=
      mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ = (exp (l-r)*A) * (exp (-l-r)*B) := by
      rw [← mul_assoc, pow_two, ← exp_add, ← exp_add,mul_mul_mul_comm (exp (l-r)),← exp_add]
      congr 2
      ring
    _ ≤ _ := by nlinarith [sq_nonneg (exp (l-r)*A - exp (-l-r)*B)]

end Orientation
