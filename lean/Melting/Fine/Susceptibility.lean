import Melting.Fine.Longitudinal

/-! Uniform constants at fixed positive core cost. -/
noncomputable section
open Orientation Real Filter
open scoped Topology
namespace Melting.Fine
namespace Strain

def exponent (w : ℝ) := π^2 / (4*(1+24*w))
def prefactor (w : ℝ) :=
  73728 * ((4*(2*π)^2+2*(2*π)^2) * (exp 1*Hot.totalTaxi) / eps^2) / (exponent w*w)
def threshold (w : ℝ) := min (eps/4) (π*(Hot.limitScale/2)) / (1+24*w)

variable {w β : ℝ}

lemma exponent_pos (hw : 0 < w) : 0 < exponent w := by unfold exponent; positivity
lemma prefactor_pos (hw : 0 < w) : 0 < prefactor w := by
  have := Hot.taxi_pos
  have h := exponent_pos hw
  unfold prefactor eps; positivity
lemma threshold_pos (hw : 0 < w) : 0 < threshold w := by
  have := Hot.scale_pos
  unfold threshold eps; positivity

lemma high (hw : 0 < w) (hb : 0 < β) (ht : β ≤ threshold w) :
    Small (rate w β / π) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ((le_div_iff₀ (by positivity : 0 < 1+24*w)).mp ht)
  have hd := rate_pos hw hb
  have hs : 2*(rate w β/π) ≤ Hot.limitScale := by
    rw [← mul_div_assoc,div_le_iff₀ pi_pos]
    unfold rate; linarith
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ pi_pos]
    unfold eps at h₁
    unfold rate
    nlinarith [Real.pi_gt_three]
  · rwa [mul_div_cancel₀ _ pi_ne_zero]
  · exact (Hot.scale_bound (by positivity) hs).trans (by norm_num)

lemma error_estimate (hw : 0 < w) (hb : 0 < β) :
    73728 * curvature (rate w β/π)/(β*w) ≤ error (prefactor w) (exponent w) β := by
  have hd := exponent_pos hw
  have h₁ : price (rate w β / π) = exp 1 * Hot.totalTaxi *
      exp (-exponent w/β) * exp (-exponent w/β) := by
    rw [price,mul_right_comm _ Hot.totalTaxi,mul_right_comm _ Hot.totalTaxi,
      ← exp_add,← exp_add]
    congr 2
    unfold rate exponent
    field_simp; ring
  have h₂ : exponent w / β * exp (-exponent w/β) ≤ 1 := by
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith only [add_one_le_exp (exponent w / β)]
  unfold curvature
  rw [h₁]
  have hc : 0 < error (prefactor w) (exponent w) β :=
    mul_pos (prefactor_pos hw) (exp_pos _)
  apply le_trans _ (mul_le_of_le_one_right hc.le h₂)
  apply le_of_eq
  unfold error prefactor
  have hε : 0 < eps := by norm_num [eps]
  field_simp

end Strain

theorem chi_bounds (w : ℝ) (hw : 0 < w) :
    ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧ ∀ β : ℝ, 0 < β → β ≤ b →
      (1-error C c β ≤ susceptibility w β ∧ susceptibility w β ≤ 1) ∧
      ∀ k, k ≠ 0 → 1-error C c β-384*Orientation.sq k ≤ coefficient w β k := by
  refine ⟨Strain.threshold w,Strain.prefactor w,Strain.exponent w,Strain.threshold_pos hw,
    Strain.prefactor_pos hw,Strain.exponent_pos hw,?_⟩
  intro β hb ht
  have he := Strain.error_estimate hw hb
  have hr := Strain.high hw hb ht
  have hs : π * (Strain.rate w β / π) = Strain.rate w β := mul_div_cancel₀ _ pi_ne_zero
  exact ⟨⟨(sub_le_sub_left he 1).trans (Strain.susceptibility_lower hw hb hr hs),
    (susceptibility_bounds hw hb).2⟩,fun k hk =>
    (sub_le_sub_right (sub_le_sub_left he 1) _).trans (Strain.coefficient_lower hw hb hr hs hk)⟩

end Melting.Fine
