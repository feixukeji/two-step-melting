import Orientation.Joint.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Extract a single Fourier pair and charge its phase shift. -/
noncomputable section
open Real MeasureTheory
namespace Orientation.Joint

def period : Measure ℝ := volume.restrict (Set.Ioc 0 (2*π))

lemma period_integrable {f : ℝ → ℝ} (hf : Continuous f) : Integrable f period :=
  hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

lemma period_wave (y : ℝ) (n : ℤ) :
    (∫ t, cos (y + t*n) ∂period) = if n = 0 then 2*π*cos y else 0 := by
  unfold period
  rw [← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]
  split
  next h => simp [h,intervalIntegral.integral_const]
  next h =>
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => sin (y + t*n) / n) _ (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · rw [mul_comm (2*π),sin_add_int_mul_two_pi]
      simp
    · intro t _
      simpa [mul_div_cancel_right₀ _ hn] using
        ((((hasDerivAt_id' t).mul_const (n:ℝ)).const_add y).sin.div_const (n:ℝ))

def harmonic (a : ℤ) (z : ℝ) (m : ℤ) :=
  spike 0 m + z/2 * (spike a m + spike (-a) m)

lemma pair_wave (a m : ℤ) (ha : a ≠ 0) (z d y : ℝ) :
    (∫ t, factor z (t*a - d) * cos (y+t*m) ∂period) =
      2*π * harmonic a z m * cos (y + d * m / a) := by
  have he (t : ℝ) : factor z (t*a - d) * cos (y+t*m) =
      cos (y+t*m) + z/2 *
        (cos (y+d+t*↑(m-a)) + cos (y-d+t*↑(m+a))) := by
    push_cast
    rw [show y+d+t*((m:ℝ)-a) = y+t*m - (t*a-d) by ring,
        show y-d+t*((m:ℝ)+a) = y+t*m + (t*a-d) by ring,cos_sub,cos_add (y+t*m)]
    unfold factor
    ring
  simp_rw [he]
  rw [integral_add (period_integrable (by fun_prop)) (period_integrable (by fun_prop)),
    integral_const_mul, integral_add (period_integrable (by fun_prop)) (period_integrable (by fun_prop)),
    period_wave,period_wave,period_wave]
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  by_cases hm : m = 0
  · subst m
    simp [harmonic,spike,ha,Ne.symm ha]
  by_cases hp : m = a
  · subst m
    have hh : a ≠ -a := by omega
    simp [harmonic,spike,ha,hh,show a+a ≠ 0 by omega,mul_div_cancel_right₀ _ ha']
    ring
  by_cases hn : m = -a
  · subst m
    have hh : -a ≠ a := by omega
    rw [show d*↑(-a)/↑a = -d by push_cast; field_simp]
    simp [harmonic,spike,ha,hh,sub_eq_add_neg]
    ring
  simp [harmonic,spike,hm,hp,hn,sub_ne_zero.mpr hp,show m+a ≠ 0 by omega]

variable {ι : Type} [Fintype ι] {k : ι → ι → ℝ} {u : ι → ℝ} {r z : ℝ}

theorem Compare.pair (h : Compare k u r) (p : ι → ℤ) {a : ℤ} (ha : a ≠ 0)
    (hz : |z| ≤ 1/4) (δ : ℝ) :
    Compare (fun i j => k i j * harmonic a z (p i - p j))
      (u + fun i => δ * p i / a) (r + 3/2 * |z| * δ^2) := by
  apply h.integrate (fun i => (p i:ℝ)) period
    (fun s t => factor z (t*a - s*δ)) (2*π) (by positivity)
  · intro s
    apply period_integrable
    unfold factor
    fun_prop
  · intro _ _
    exact lt_of_lt_of_le (by norm_num) (factor_pos hz _)
  · intro t
    simp only [zero_mul,sub_zero,one_mul,neg_mul,sub_neg_eq_add]
    rw [mul_pow,mul_comm (factor _ (_ - _))]
    apply le_trans (mul_le_mul_of_nonneg_left (factor_pair hz (t*a) δ) (sq_nonneg _))
    rw [← mul_assoc, pow_two (exp _),← exp_add,← exp_add,
      show -(3/2 * |z| * δ^2) + -(3/2 * |z| * δ^2) + 3 * |z| * δ^2 = 0 by ring,exp_zero,one_mul]
  · intro s i j y
    have H := pair_wave a (p i - p j) ha z (s*δ) y
    rw [Int.cast_sub] at H
    rw [H]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring_nf

end Orientation.Joint
