import Orientation.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Real-part estimate for powers of a centered characteristic function.
The imaginary cubic term enters twice or with a sine. This avoids both the
logarithm of the characteristic function and a cutoff at n^(1/12). -/
noncomputable section
open Orientation Real
namespace Melting.Upper

private theorem pow_errors (z : ℂ) (g R u v : ℝ) (hR : 0 ≤ R) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : ‖z‖ ≤ R) (hg : |g| ≤ R) (hi : |z.im| ≤ u*R) (hr : |z.re-g| ≤ v*R) (n : ℕ) :
    |(z^n).im| ≤ (n:ℝ)*u*R^n ∧
    |(z^n).re-g^n| ≤ ((n:ℝ)*v + (n:ℝ)^2*u^2)*R^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : |(z^n).re| ≤ R^n :=
      (Complex.abs_re_le_norm _).trans ((norm_pow z n).le.trans
        (pow_le_pow_left₀ (norm_nonneg _) hz n))
    have hz' := (Complex.abs_re_le_norm z).trans hz
    push_cast
    rw [pow_succ, pow_succ R, pow_succ g, Complex.mul_im, Complex.mul_re]
    constructor
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      apply (add_le_add (mul_le_mul h hi (abs_nonneg _) (by positivity))
        (mul_le_mul ih.1 hz' (abs_nonneg _) (by positivity))).trans
      exact le_of_eq (by ring)
    · rw [show (z^n).re*z.re - (z^n).im*z.im - g^n*g =
          (z^n).re*(z.re-g) + ((z^n).re-g^n)*g - (z^n).im*z.im by ring]
      apply (abs_sub _ _).trans
      apply (add_le_add (abs_add_le _ _) le_rfl).trans
      rw [abs_mul,abs_mul,abs_mul]
      apply (add_le_add (add_le_add (mul_le_mul h hr (abs_nonneg _) (by positivity))
        (mul_le_mul ih.2 hg (abs_nonneg _) (by positivity)))
        (mul_le_mul ih.1 hi (abs_nonneg _) (by positivity))).trans
      linarith only [show 0 ≤ ((n:ℝ)+1)*u^2*R^n*R by positivity]

lemma phase_error (z : ℂ) (g R u v x : ℝ) (hR : 0 ≤ R) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : ‖z‖ ≤ R) (hg : |g| ≤ R) (hi : |z.im| ≤ u*R) (hr : |z.re-g| ≤ v*R) (n : ℕ) :
    |(z^n * phase x).re - g^n| ≤ (x^2 + (n:ℝ)*v + 2*(n:ℝ)^2*u^2)*R^n := by
  obtain ⟨him,hre⟩ := pow_errors z g R u v hR hu hv hz hg hi hr n
  have h : |(z^n).re| ≤ R^n := (Complex.abs_re_le_norm _).trans
    ((norm_pow z n).le.trans (pow_le_pow_left₀ (norm_nonneg _) hz n))
  have hc : |cos x - 1| ≤ x^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hp : phase x = (cos x:ℂ) + (sin x:ℂ) * Complex.I := by
    simp [phase,Complex.exp_mul_I]
  rw [hp]
  simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_one,mul_zero,sub_zero,zero_add,add_zero]
  rw [show (z^n).re*cos x - (z^n).im*sin x - g^n =
    (z^n).re*(cos x-1) + ((z^n).re-g^n) - (z^n).im*sin x by ring]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (add_le_add (mul_le_mul h hc (abs_nonneg _) (by positivity)) hre)
    (mul_le_mul him abs_sin_le_abs (abs_nonneg _) (by positivity))).trans
  have hs : 0 ≤ (|x| - n*u)^2 * R^n := by positivity
  have hs' : 0 ≤ (n*u)^2 * R^n := by positivity
  have hsq := congrArg (fun a => a * R^n) (sq_abs x)
  linarith only [hs,hs',hsq]

end Melting.Upper
