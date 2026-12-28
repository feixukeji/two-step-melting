import Melting.Fine.Curvature

/-! Relative error in a pair of real translates of the positive
remainder. The bound is uniform in the point of evaluation. -/
noncomputable section
open Orientation MeasureTheory Real Finset Melting.Hot
namespace Melting.Fine.Strain

variable {r : ℝ}

lemma zero_series (hr : 0 < r) (hu : r ≤ π) : 1 ≤ ‖series₂ r 0‖ := by
  have h := (series₂_eq hr hu 0).1
  have he : 1 ≤ (series₂ r 0).re := by
    unfold series₂
    rw [Complex.re_tsum h]
    have hh (n) : 0 ≤ (term₂ r 0 n).re := by
      rw [term₂,show dot (cast n) 0 = 0 by simp [dot],phase_zero,mul_one,Complex.ofReal_re]
      unfold coeff₂ coeff; positivity
    have h₁ : Summable (fun n => (term₂ r 0 n).re) :=
      h.norm.of_nonneg_of_le hh (fun n => Complex.re_le_norm _)
    simpa [term₂,dot,coeff₂,coeff] using h₁.le_tsum 0 (fun i _ => hh i)
  exact he.trans (Complex.re_le_norm _)

lemma pref_bound (hr : 0 < r) (hu : r ≤ π) : ‖pref r ^ 2‖ ≤ 2*level (π*r) := by
  have h₀ := (series₂_eq hr hu 0).2
  have he : ‖pref r ^ 2‖ ≤ kernel (π*r) 0 := by
    have hh := congrArg norm h₀
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (kernel_pos (by positivity) _)] at hh
    exact (le_mul_of_one_le_right (norm_nonneg _) (zero_series hr hu)).trans_eq hh.symm
  unfold level eps
  linarith [norm_nonneg (pref r ^ 2)]

lemma small_diff (hr : 0 < r) (hu : 4*r ≤ π) (x y : V) :
    |small (π*r) (x+y)-small (π*r) x| ≤ 2 * (2*π*√(size y)*price r) ∧
    |small (π*r) (x+y)-small (π*r) x + (small (π*r) (x+ -y)-small (π*r) x)| ≤
      2 * ((2*π)^2 * size y * price r) := by
  have hp : r ≤ π := by linarith
  let L := (pref r)^2 / (level (π*r) : ℂ)
  have hl : ‖L‖ ≤ 2 := by
    have hL := level_pos (mul_pos pi_pos hr)
    rw [show L = _ from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,
      div_le_iff₀ hL]
    exact pref_bound hr hp
  have he (z) : ((small (π*r) (x+z)-small (π*r) x : ℝ) : ℂ) =
      L * (series₂ r (x+z)-series₂ r x) := by
    unfold small L
    push_cast
    rw [(series₂_eq hr hp _).2,(series₂_eq hr hp _).2]; ring
  obtain ⟨h₁,h₂⟩ := price_bounds hr hu x y
  constructor
  · rw [← Real.norm_eq_abs,← Complex.norm_real,he,norm_mul]
    exact mul_le_mul hl h₁ (norm_nonneg _) (by norm_num)
  · rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_add,he,he,← mul_add,norm_mul]
    exact mul_le_mul hl h₂ (norm_nonneg _) (by norm_num)

def curvature (r : ℝ) := (4*(2*π)^2+2*(2*π)^2) * price r / eps^2

lemma curvature_nonneg (r : ℝ) : 0 ≤ curvature r := by
  have := price_pos r
  unfold curvature; positivity

lemma sharp_pair (hr : 0 < r) (hu : 4*r ≤ π) (hs : π*r ≤ eps/4) (hd : price r ≤ 1)
    (x y : V) :
    (1-curvature r*size y) * small (π*r) x ^ 2 ≤
      small (π*r) (x+y) * small (π*r) (x+ -y) := by
  let A := small (π*r) x
  let b := small (π*r) (x+y) - A
  let c := small (π*r) (x+ -y) - A
  have ha : eps ≤ A := (small_bounds (by positivity) hs _).1
  have ha' : A ≤ 1 := (small_bounds (by positivity) hs _).2.trans (by norm_num)
  have hy := size_nonneg y
  have hp := price_pos r
  have hd' : price r ^ 2 ≤ price r := by nlinarith
  have hb : |b| ≤ 2*(2*π*√(size y)*price r) := (small_diff hr hu x y).1
  have hc : |c| ≤ 2*(2*π*√(size y)*price r) := by
    simpa [c,A,size] using (small_diff hr hu x (-y)).1
  have hbc : -(4*(2*π)^2*size y*price r) ≤ b*c := by
    have h := mul_le_mul hb hc (abs_nonneg _) ((abs_nonneg _).trans hb)
    rw [← abs_mul,← pow_two,mul_pow,mul_pow,mul_pow,sq_sqrt hy] at h
    linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_left hd'
      (show 0 ≤ (2*π)^2 * size y by positivity)]
  have heps : 0 < eps := by norm_num [eps]
  have ha₀ := heps.trans_le ha
  have had : -(2 * ((2*π)^2 * size y * price r)) ≤ A*(b+c) := by
    have h : |b+c| ≤ _ := (small_diff hr hu x y).2
    exact (abs_le.mp (show |A*(b+c)| ≤ _ by
      rw [abs_mul,abs_of_pos ha₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans h)).1
  have hfee := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ heps.le ha 2)
    (mul_nonneg (curvature_nonneg r) hy)
  rw [show curvature r * size y * eps^2 =
      (4*(2*π)^2+2*(2*π)^2)*price r*size y by unfold curvature; field_simp] at hfee
  have h₁ : small (π*r) (x+y) = A+b := by unfold b; ring
  have h₂ : small (π*r) (x+ -y) = A+c := by unfold c; ring
  rw [h₁,h₂]
  change (1-curvature r*size y)*A^2 ≤ _
  linarith only [had,hbc,hfee]

end Melting.Fine.Strain
