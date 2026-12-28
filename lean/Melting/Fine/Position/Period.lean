import Melting.Fine.Position.Support
import Melting.BondMean

/-! The periodized diagonal Gaussian has a positive, constant lower
bound. Dividing by this bound gives a nonnegative bond expansion. -/
noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Fine.Pos
open Hot

def kernel (r x : ℝ) (n : ℤ) := exp (-π*r*((n:ℝ) + x)^2)
def theta (r x : ℝ) := ∑' n, kernel r x n

variable {r : ℝ}

lemma theta_meas (r : ℝ) : Measurable (theta r) :=
  Measurable.tsum (f := fun n x => kernel r x n) (fun _ => by unfold kernel; fun_prop)

lemma theta_periodic (r x : ℝ) (m : ℤ) : theta r (x + m) = theta r x := by
  unfold theta
  rw [← (Equiv.addRight m).tsum_eq (kernel r x)]
  exact tsum_congr fun n => by simp only [kernel,Equiv.coe_addRight,Int.cast_add]; ring_nf

lemma kernel_sum (hr : 0 < r) (x : ℝ) : Summable (kernel r x) := by
  apply (direct_sum hr 0 x).norm.congr
  intro n
  rw [direct,kernel,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _)]

lemma kernel_int (hr : 0 < r) (x : ℝ) :
    (∫ n, kernel r x n ∂Measure.count) = theta r x := by
  rw [integral_countable (integrable_count_iff.mpr (kernel_sum hr x).norm)]
  simp [theta,Measure.real]

def err (r : ℝ) := exp (1-π/r) * totalTaxi

lemma err_pos (r : ℝ) : 0 < err r := mul_pos (exp_pos _) taxi_pos

lemma series_bound (hr : 0 < r) (hu : r ≤ π) (x : ℝ) :
    ‖(∑' n : ℤ, (coeff r 0 n : ℂ) * unitPhase (n*x)) - 1‖ ≤ err r := by
  let f : ℤ → ℂ := fun n => (coeff r 0 n : ℂ) * unitPhase (n*x)
  let g : ℤ → ℂ := fun n => if n = 0 then 0 else f n
  let j : ℤ → Label := fun n => ((n,0),0)
  have hj : Function.Injective j := fun _ _ h => congrArg (fun z : Label => z.1.1) h
  let w := fun z : Label => exp (1-π/r) * exp (-taxi z)
  have hs : Summable w := summable_taxi.mul_left _
  have hg (n : ℤ) : ‖g n‖ ≤ w (j n) := by
    by_cases hn : n = 0
    · rw [show g n = 0 from ite_eq_left hn,norm_zero]
      exact mul_nonneg (exp_nonneg _) (exp_nonneg _)
    have hz : j n ≠ 0 := fun h => hn (hj h)
    have he : ‖g n‖ = threeCoeff r 0 (j n) := by
      rw [show g n = f n from ite_eq_right hn]
      unfold f
      rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (show 0 < coeff r 0 n from exp_pos _)]
      simp [j,threeCoeff,coeff]
    rw [he]
    exact unmarked_bound hr hu _ hz
  have hsum : Summable (fun n => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg (hs.comp_injective hj)
  have h₀ : f 0 = 1 := by simp [f,coeff]
  have hf : Summable f := scalar_summable hr hu 0 x
  change ‖(∑' n, f n) - 1‖ ≤ _
  rw [hf.tsum_eq_add_tsum_ite 0,h₀,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm hsum).trans
  apply (hsum.tsum_le_tsum_of_inj j hj
    (fun _ _ => mul_nonneg (exp_nonneg _) (exp_nonneg _)) hg hs).trans
  rw [err,totalTaxi,← tsum_mul_left]

lemma theta_bounds (hr : 0 < r) (hu : r ≤ π) (x : ℝ) :
    ‖pref r‖ * (1-err r) ≤ theta r x ∧ theta r x ≤ ‖pref r‖ * (1+err r) := by
  let z := ∑' n : ℤ, (coeff r 0 n : ℂ) * unitPhase (n*x)
  have he : (theta r x : ℂ) = pref r * z := by
    rw [theta,Complex.ofReal_tsum,← show (∑' n, direct r 0 x n) = pref r * z from
      periodize hr 0 x]
    exact tsum_congr fun n => by simp [direct,kernel]
  have hn : 0 ≤ theta r x := tsum_nonneg fun _ => exp_nonneg _
  have ht := congrArg norm he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,norm_mul] at ht
  have hb : |‖z‖ - 1| ≤ err r := by
    simpa only [norm_one] using (abs_norm_sub_norm_le z 1).trans (series_bound hr hu x)
  rw [ht]
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)⟩

def cutoff := min (limitScale / 2) (π/64)
def rate (r : ℝ) := π / (4*r)

lemma cutoff_pos : 0 < cutoff := lt_min (half_pos scale_pos) (by positivity)
lemma rate_pos (hr : 0 < r) : 0 < rate r := by unfold rate; positivity

lemma small_error (hr : 0 < r) (hu : r ≤ cutoff) :
    err r ≤ 1/2 ∧ 16 * err r ≤ activity (rate r) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
  have hs : err (2*r) ≤ 1/32768 := scale_bound (by positivity) (by linarith)
  have ha : 16 ≤ rate r := by
    unfold rate
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hb : 16 ≤ exp (rate r) := by linarith [add_one_le_exp (rate r)]
  have he : exp (rate r) * err r = err (2*r) * exp (-rate r) := by
    unfold err rate
    rw [← mul_assoc,← exp_add,mul_right_comm _ totalTaxi,← exp_add]
    congr 2
    field_simp
    ring
  have hc : 16 * err r ≤ activity (rate r) :=
    (mul_le_mul_of_nonneg_right hb (err_pos _).le).trans
      (he.le.trans (mul_le_mul_of_nonneg_right hs (exp_nonneg _)))
  refine ⟨?_,hc⟩
  have hh : exp (-rate r) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold activity at hc
  linarith

def base (r : ℝ) := (‖pref r‖ * (1-err r)) ^ 2
def remainder (r : ℝ) (X : V) := theta r X.1 * theta r X.2 / base r - 1

lemma base_pos (hr : 0 < r) (hu : r ≤ cutoff) : 0 < base r := by
  have hp : pref r ≠ 0 := one_div_ne_zero (Complex.cpow_ne_zero_iff.mpr
    (.inl (by exact_mod_cast hr.ne')))
  have he : 0 < 1-err r := by linarith [(small_error hr hu).1]
  exact pow_pos (mul_pos (norm_pos_iff.mpr hp) he) _

lemma bond_bounds (hr : 0 < r) (hu : r ≤ cutoff) (X : V) :
    0 ≤ remainder r X ∧ remainder r X ≤ activity (rate r) := by
  have hp : r ≤ π := by linarith [(le_min_iff.mp hu).2,pi_pos]
  obtain ⟨hl,hh⟩ := theta_bounds hr hp X.1
  obtain ⟨hl',hh'⟩ := theta_bounds hr hp X.2
  obtain ⟨he,ha⟩ := small_error hr hu
  have hm : 0 ≤ ‖pref r‖ * (1-err r) := mul_nonneg (norm_nonneg _) (by linarith)
  have hb := base_pos hr hu
  unfold remainder
  constructor
  · rw [sub_nonneg,le_div_iff₀ hb,one_mul,base,pow_two]
    exact mul_le_mul hl hl' hm (hm.trans hl)
  apply le_trans _ ha
  rw [sub_le_iff_le_add,div_le_iff₀ hb]
  apply (mul_le_mul hh hh' (hm.trans hl') (hm.trans (hl.trans hh))).trans
  have h : (1+err r)^2 ≤ (16*err r + 1) * (1-err r)^2 := by
    have hl : (1:ℝ)/4 ≤ (1-err r)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hl (err_pos r).le]
  rw [← pow_two,base,mul_pow,mul_pow,mul_left_comm (16 * _ + 1)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma factor (hr : 0 < r) (hu : r ≤ cutoff) (X : V) :
    theta r X.1 * theta r X.2 = base r * (1 + remainder r X) := by
  rw [remainder,add_sub_cancel, mul_div_cancel₀ _ (base_pos hr hu).ne']

end Melting.Fine.Pos
