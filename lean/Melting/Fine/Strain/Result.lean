import Melting.Fine.Strain.Partition
import Melting.Fine.Strain.Calculus

/-! Vanishing infinitesimal strain response at sufficiently high temperature
for any fixed positive quadratic core cost. -/
noncomputable section
open Orientation Real Filter
open scoped Topology
namespace Melting.Fine
namespace Strain
variable {w β : ℝ}

private lemma lower_factor {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1-(x+y) ≤ exp (-x)*(1-y) := by
  have he : exp (-x) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  linarith only [add_one_le_exp (-x),mul_le_mul_of_nonneg_right he hy]

theorem ratio (hw : 0 < w) (hb : 0 < β) (hu : rate w β ≤ eps/4)
    (Λ : Region) (F : Orientation.Strain) {M : ℝ}
    (hM : ∀ e, size (d (potential F) e) ≤ M) (s : ℝ) :
    1 - (fee Λ F w β + 192*M*(rim Λ).card)*s^2 ≤
      mass Λ (quadratic w) β F s 0 / mass Λ (quadratic w) β F 0 0 := by
  have h₁ := compare_ratio hw hb Λ F s
  have h₂ := compare_ratio hw hb Λ F (-s)
  rw [mass_even hw hb] at h₂
  let t := fee Λ F w β*s^2
  let a := 192*s^2*M*(rim Λ).card
  have hm : 0 ≤ M := (size_nonneg _).trans (hM 0)
  have h₀ : 0 < independentZ Λ F w β 0 := part_pos _ (target_int hw hb Λ F 0)
  have ht := total_pair Λ (rate_pos hw hb) hu (potential F) hM s
  have hp : 2 * (exp (-t)*(1-a)) ≤
      independentZ Λ F w β s / independentZ Λ F w β 0 +
      independentZ Λ F w β (-s) / independentZ Λ F w β 0 := by
    rw [← add_div,le_div_iff₀ h₀]
    simp only [independent_eval hw hb hu,neg_sq,zero_pow (by decide : 2 ≠ 0),mul_zero,
      exp_zero,one_mul,zero_smul,neg_mul]
    have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg (exp_nonneg (-t))
      (pow_nonneg (level_pos (rate_pos hw hb)).le (edges Λ).card))
    unfold t a at *
    linarith only [hh]
  have hf := lower_factor (show 0 ≤ t from mul_nonneg (fee_nonneg Λ F hw hb) (sq_nonneg _))
    (show 0 ≤ a by unfold a; positivity)
  rw [show (fee Λ F w β + 192*M*(rim Λ).card)*s^2 = t+a by unfold t a; ring]
  linarith only [hp,h₁,h₂,hf]

theorem limit (hw : 0 < w) (hb : 0 < β) (hu : rate w β ≤ eps/4)
    (F : Orientation.Strain) : BoxLimit (response w β F) 0 := by
  obtain ⟨M,hm,hM⟩ := uniform F
  let C := 4 * (2*β*w*(72*M) + 192*M*12) / β
  have h (x : T) (n : ℕ) : 0 ≤ response w β F (box x n) ∧
      response w β F (box x n) ≤ C / (n+1) := by
    obtain ⟨h₁,h₂⟩ := second_bounds hw hb (box_ne x n) F
      (ratio hw hb hu (box x n) F (fun e => (hM e).1))
    refine ⟨h₁,h₂.trans ?_⟩
    have hr : ((rim (box x n)).card:ℝ) ≤ 12*(n+1) := by exact_mod_cast rim_bound x n
    have hf := boundary_bound x n hm (fun e => (hM e).2)
    rw [card_box,fee]
    push_cast
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2*β*w))
        (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 192*M)))
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
    exact le_of_eq (by unfold C; field_simp)
  intro x
  have ht : Tendsto (fun n : ℕ => C / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (h (x n) n).1) (fun n => (h (x n) n).2)

end Strain

theorem elastic : ∀ w : ℝ, 0 < w → ∃ b : ℝ, 0 < b ∧
    ∀ β : ℝ, 0 < β → β ≤ b → Elastic w β := by
  intro w hw
  refine ⟨(Strain.eps/4)/(1+24*w),by unfold Strain.eps; positivity,?_⟩
  intro β hb hu F
  exact ⟨fun _ h => Strain.regular hw hb h.1 F,
    Strain.limit hw hb ((le_div_iff₀ (by positivity)).mp hu) F⟩

end Melting.Fine
