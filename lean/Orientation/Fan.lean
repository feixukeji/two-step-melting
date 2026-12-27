import Orientation.Reciprocal
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A logarithmic flow by averaging over successive rows of a triangle.
A uniform mass on row i sends fractions (i+1-j)/(i+2), (j+1)/(i+2)
to the two neighbors on row i+1. -/
noncomputable section
open Finset Real
namespace Orientation

abbrev Layers := ℕ → ℕ → ℝ

def rowMean (v : Layers) (i : ℕ) :=
  (∑ j ∈ range (i+1), v i j) / (i+1 : ℝ)
def rowCost (v : Layers) (i j : ℕ) :=
  (v (i+1) j - v i j)^2 + (v (i+1) (j+1) - v i j)^2
def rowFlux (v : Layers) (i j : ℕ) :=
  ((i:ℝ)+1-j)*(v (i+1) j - v i j) + ((j:ℝ)+1)*(v (i+1) (j+1) - v i j)

lemma flux_sum (v : Layers) (i : ℕ) :
    ∑ j ∈ range (i+1), rowFlux v i j =
      (i+1:ℝ)*(i+2)*(rowMean v (i+1) - rowMean v i) := by
  let f := fun j : ℕ => (j:ℝ)*v (i+1) j
  have he (j : ℕ) : rowFlux v i j =
      ((i+1:ℝ)*v (i+1) j - (i+2:ℝ)*v i j) + (f (j+1) - f j) := by
    unfold rowFlux f
    push_cast
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_range_sub]
  unfold f rowMean
  rw [sum_range_succ _ (i+1)]
  push_cast
  rw [show (i:ℝ) + 1 + 1 = i + 2 by ring]
  field_simp
  ring

private lemma mix_sq (a b r s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*r+b*s)^2 ≤ (a+b)^2*(r^2+s^2) := by
  linarith only [sq_nonneg (a*s-b*r),mul_nonneg (mul_nonneg ha hb)
    (add_nonneg (sq_nonneg r) (sq_nonneg s))]

lemma row_estimate (v : Layers) (i : ℕ) :
    (rowMean v (i+1) - rowMean v i)^2 ≤
      ((i:ℝ)+1)⁻¹ * ∑ j ∈ range (i+1), rowCost v i j := by
  have hp : (0:ℝ) < i+1 := by positivity
  have hq : (0:ℝ) < i+2 := by positivity
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (i+1))
    (r := rowFlux v i) (f := fun _ => ((i:ℝ)+2)^2) (g := rowCost v i)
    (fun _ _ => sq_nonneg _) (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (by
      intro j hj
      have hj' : (j:ℝ) ≤ i+1 := by exact_mod_cast (mem_range.mp hj).le
      unfold rowFlux rowCost
      convert mix_sq ((i:ℝ)+1-j) (j+1) (v (i+1) j - v i j)
        (v (i+1) (j+1) - v i j) (by linarith) (by positivity) using 2
      ring)
  rw [flux_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  rw [inv_mul_eq_div,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show 0 < ((i:ℝ)+1)*((i:ℝ)+2)^2 by positivity)
  linarith only [h]

def fanCost (v : Layers) (n : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range (i+1), rowCost v i j

theorem fan_estimate (v : Layers) (n : ℕ) :
    (rowMean v n - v 0 0)^2 ≤ (1 + log n) * fanCost v n := by
  have hz : rowMean v 0 = v 0 0 := by simp [rowMean]
  let g := fun i => ∑ j ∈ range (i+1), rowCost v i j
  have hg (i) : 0 ≤ g i := sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (range n)
    (r := fun i => rowMean v (i+1) - rowMean v i) (f := fun i => ((i:ℝ)+1)⁻¹)
    (g := g) (fun _ _ => by positivity) (fun i _ => hg i) (fun i _ => row_estimate v i)
  rw [sum_range_sub,hz] at h
  have hl : (∑ i ∈ range n, ((i:ℝ)+1)⁻¹) ≤ 1 + log n := by
    simpa [harmonic] using harmonic_le_one_add_log n
  exact h.trans (mul_le_mul_of_nonneg_right hl (sum_nonneg fun i _ => hg i))

end Orientation
