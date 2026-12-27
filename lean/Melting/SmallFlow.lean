import Melting.Periodize

noncomputable section
open Orientation Real Filter Finset
namespace Melting.Hot

def totalTaxi := ∑' z : Label, exp (-taxi z)

lemma taxi_pos : 0 < totalTaxi :=
  summable_taxi.tsum_pos (fun _ => exp_nonneg _) 0 (exp_pos _)

lemma coeff_summable {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) (F : Offset) :
    Summable (threeCoeff r F) := by
  have h := summable_taxi.comp_injective (show Function.Injective
    (fun z => z - shiftInt F) from fun a b h => by simpa using h)
  exact Summable.of_nonneg_of_le (fun _ => by unfold threeCoeff coeff; positivity)
    (marked_bound hr hr' F) (h.mul_left _)

lemma sum_marked {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) (F : Offset) (D : Finset Label) :
    ∑ z ∈ D, threeCoeff r F z ≤ exp 6 * totalTaxi := by
  apply (sum_le_sum fun z _ => marked_bound hr hr' F z).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
  let f := fun z => z - shiftInt F
  have h : Function.Injective f := fun a b h => by simpa [f] using h
  have ht := summable_taxi.sum_le_tsum (D.image f) (fun _ _ => exp_nonneg _)
  rw [sum_image h.injOn] at ht
  exact ht

lemma sum_unmarked {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) (D : Finset Label) (hd : 0 ∉ D) :
    ∑ z ∈ D, threeCoeff r 0 z ≤ exp (1-π/r) * totalTaxi := by
  apply (sum_le_sum fun z hz => unmarked_bound hr hr' z
    (show z ≠ 0 from fun h => hd (h ▸ hz))).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (summable_taxi.sum_le_tsum D (fun _ _ => exp_nonneg _))
    (exp_nonneg _)

def limitScale := π / (1 + |log (32768 * totalTaxi)|)
def markConstant := max 1 (32768 * (exp 6 * totalTaxi))

lemma scale_pos : 0 < limitScale := by unfold limitScale; positivity
lemma scale_le : limitScale ≤ π := by
  unfold limitScale; apply div_le_self pi_pos.le; simp

lemma scale_bound {r : ℝ} (hr : 0 < r) (h : r ≤ limitScale) :
    exp (1-π/r) * totalTaxi ≤ 1/32768 := by
  have hp := taxi_pos
  have ht : 1 + |log (32768*totalTaxi)| ≤ π/r :=
    (le_div_iff₀ hr).mpr (by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp h)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32768),mul_assoc,mul_comm totalTaxi,
    ← exp_log (show 0 < 32768 * totalTaxi by positivity),← exp_add,exp_le_one_iff]
  linarith [le_abs_self (log (32768 * totalTaxi))]

structure Mark (Λ : Region) where
  D : Finset Edge
  sub : D ⊆ edges Λ
  F : Edge → Offset
  support : ∀ e, e ∉ D → F e = 0

variable {Λ : Region}

def gaussianCurrent (M : Mark Λ) (r : ℝ) (v : Label → V) (m : Label → ℝ)
    (hv : v 0 = 0) (hm : m 0 = 0) : Current Label Λ where
  marked := M.D
  subset := M.sub
  vec := v
  scalar := m
  vzero := hv
  szero := hm
  bare _ := threeCoeff r 0
  shifted e := threeCoeff r (M.F e)
  bare_zero _ := by simp [threeCoeff,coeff]
  same e he z := by rw [M.support e he]
  nonneg _ _ := by unfold threeCoeff coeff; positivity
  shift_nonneg _ _ := by unfold threeCoeff coeff; positivity

theorem gaussian_small (M : Mark Λ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ limitScale)
    (v : Label → V) (m : Label → ℝ) (hv : v 0 = 0) (hm : m 0 = 0) :
    (gaussianCurrent M r v m hv hm).Small (1/32768) markConstant := by
  refine ⟨by norm_num,le_max_left _ _,?_⟩
  intro e D hD
  change (∑ z ∈ D, threeCoeff r (M.F e) z) ≤
    1/32768 * (if e ∈ M.D then markConstant else 1)
  split
  · have h := sum_marked hr (hr'.trans scale_le) (M.F e) D
    have ht : 32768 * (exp 6 * totalTaxi) ≤ markConstant := le_max_right _ _
    linarith
  next he =>
    rw [M.support _ he,mul_one]
    exact (sum_unmarked hr (hr'.trans scale_le) D (hD he)).trans (scale_bound hr hr')

end Melting.Hot
