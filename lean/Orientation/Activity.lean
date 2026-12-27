import Orientation.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Scalar estimates in the separation and positivity arguments. -/
noncomputable section
open Real
namespace Orientation

def factor (z x : ℝ) := 1 + z * cos x

theorem convex_step (a b x y : ℝ) :
    factor a x * factor b y =
      factor (3*a) x / 3 + factor (3*b) y / 3 +
        (factor (3*a*b) (x+y) + factor (3*a*b) (x-y)) / 6 := by
  simp only [factor,cos_add,cos_sub]
  ring

/-- One constant A dominates all the packing and initial weight losses.
The threshold is chosen before the physical parameters. -/
theorem activity (A C₂ : ℝ) (hA : 1 ≤ A) (hC : 0 < C₂) :
    ∃ c T : ℝ, 0 < c ∧ 0 < T ∧
      ∀ (w₀ β W m n L K : ℝ), 0 < w₀ → 0 < β → 1 ≤ W → 0 ≤ m → n ≤ W → 0 ≤ L →
        L ≤ A * (n + m) → T ≤ min 1 w₀ * β →
        |K| ≤ exp (A * L - (β*w₀-A) * W) →
        let z := K * exp (-β*m/(4*C₂))
        |z| ≤ exp (-c * (min 1 w₀ * β) * (W+L)) ∧
        exp (-c * (min 1 w₀ * β) * (W+L)) ≤ 1/4 := by
  let d := min 1 (1/(4*C₂))
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  let c := d / (2*(A+1))
  have hp : 0 < A := by linarith
  have hc : 0 < c := by unfold c; positivity
  have heq : c * (A+1) = d / 2 := by unfold c; field_simp
  refine ⟨c,max (A/c) (3/c),hc,lt_max_of_lt_left (by positivity),?_⟩
  intro w₀ β W m n L K hw hb hW hm hn hL hcount ht hK
  let r := min 1 w₀ * β
  have hr : 0 < r := mul_pos (lt_min zero_lt_one hw) hb
  have ht₁ : A ≤ r*c := (div_le_iff₀ hc).mp ((le_max_left _ _).trans ht)
  have ht₂ : 3 ≤ r*c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans ht)
  have hW' : 0 ≤ W := by linarith
  have hcost : W + L ≤ (A+1) * (W+m) := by
    nlinarith [mul_le_mul_of_nonneg_left hn hp.le]
  have hc₁ : d * r ≤ β*w₀ := by
    apply le_trans (mul_le_of_le_one_left hr.le (show d ≤ 1 from min_le_left _ _))
    rw [mul_comm β]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le
  have hc₂ : d * r ≤ β/(4*C₂) := by
    have hr' : r ≤ β := mul_le_of_le_one_left hb.le (min_le_left _ _)
    apply le_trans (mul_le_mul (show d ≤ 1/(4*C₂) from min_le_right _ _) hr' hr.le
      (by positivity))
    exact le_of_eq (by ring)
  constructor
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_right hK (exp_nonneg _)).trans
    rw [← exp_add,exp_le_exp]
    change _ ≤ -c * r * (W+L)
    have h₁ := mul_le_mul_of_nonneg_right ht₁ (add_nonneg hW' hL)
    have h₂ := mul_le_mul_of_nonneg_left hcost (mul_pos hc hr).le
    have h₃ := congrArg (fun t => t * r * (W+m)) heq
    rw [show -β*m/(4*C₂) = -(β/(4*C₂))*m by ring]
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hc₁ hW',
      mul_le_mul_of_nonneg_right hc₂ hm]
  · change exp (-c * r * (W+L)) ≤ _
    rw [neg_mul,neg_mul,exp_neg,one_div,inv_le_inv₀ (by positivity) (by norm_num)]
    apply le_trans _ (add_one_le_exp _)
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ W+L by linarith) (mul_pos hc hr).le]

lemma factor_pos {z : ℝ} (hz : |z| ≤ 1/4) (x : ℝ) : 3/4 ≤ factor z x := by
  have h : |z * cos x| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hz
  unfold factor
  linarith [(abs_le.mp h).1]

end Orientation
