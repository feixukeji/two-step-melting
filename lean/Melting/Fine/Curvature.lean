import Melting.Fine.Position.Period
import Melting.Fine.Strain.Partition

/-! Second differences of one periodized bond. The power of frequency
from differentiation can be paid for by half the Gaussian exponent. -/
noncomputable section
open Orientation Real MeasureTheory
open Melting.Hot
namespace Melting.Fine.Strain

variable {r : ℝ}

def coeff₂ (s : ℝ) (n : T) := coeff s 0 n.1 * coeff s 0 n.2
def term₂ (s : ℝ) (x : V) (n : T) : ℂ :=
  coeff₂ s n * unitPhase (dot (cast n) x)
def series₂ (s : ℝ) (x : V) := ∑' n, term₂ s x n

lemma series₂_eq (hr : 0 < r) (hu : r ≤ π) (x : V) :
    Summable (term₂ r x) ∧ (kernel (π*r) x : ℂ) = (pref r)^2 * series₂ r x := by
  let f := fun (y : ℝ) (n : ℤ) => (coeff r 0 n : ℂ)*unitPhase (n*y)
  have ha (y : ℝ) : Summable (f y) := scalar_summable hr hu _ _
  have ht : term₂ r x = fun n => f x.1 n.1 * f x.2 n.2 := by
    funext n; simp [term₂,coeff₂,f,dot,cast,phase_add]; ring
  refine ⟨by rw [ht]; exact summable_mul_of_summable_norm (ha _).norm (ha _).norm,?_⟩
  have he (n : T) :
      (atom (π*r) x n : ℂ) = direct r 0 (-x.1) n.1 * direct r 0 (-x.2) n.2 := by
    simp only [direct,zero_mul,phase_zero,mul_one,← Complex.ofReal_mul,← exp_add,atom]
    congr 2; ring
  have hs (t : ℝ) : (∑' n, direct r 0 (-t) n) = pref r * (∑' n, f t n) := by
    rw [periodize hr,← (Equiv.neg ℤ).tsum_eq (f t)]
    congr 1
    exact tsum_congr fun n => by simp [f,coeff]
  rw [kernel,Complex.ofReal_tsum,series₂,ht,← tsum_mul_tsum_of_summable_norm
    (ha _).norm (ha _).norm]
  simp_rw [he]
  rw [← tsum_mul_tsum_of_summable_norm (direct_sum hr 0 _).norm (direct_sum hr 0 _).norm,
    hs,hs]
  ring

def price (r : ℝ) := exp (1-π/(2*r))*totalTaxi

lemma price_pos (r : ℝ) : 0 < price r := mul_pos (exp_pos _) taxi_pos

lemma freq_small (hr : 0 < r) (hu : 4*r ≤ π) (n : T) :
    coeff₂ r n * size (cast n) ≤ exp (1-π/(2*r)) * exp (-taxi (n,0)) := by
  by_cases hn : n = 0
  · subst n; simp [size,cast]; positivity
  have hh := unmarked_bound (by positivity : 0 < 2*r) (by linarith : 2*r ≤ π)
    (n,0) (by simp [hn])
  apply le_trans _ hh
  let a := size (cast n)
  have hc : π/(2*r) ≥ 1 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have ha : 0 ≤ a := size_nonneg _
  have hd : a ≤ exp (π/(2*r)*a) :=
    (le_mul_of_one_le_left ha hc).trans ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _))
  have he : coeff₂ r n = exp (-(π/r)*a) := by
    simp [coeff₂,coeff,← exp_add,a,cast,size]; ring_nf
  rw [he]
  apply (mul_le_mul_of_nonneg_left hd (exp_nonneg _)).trans_eq
  simp [threeCoeff,coeff,a,size,cast]
  rw [← exp_add,← exp_add]
  congr 1
  field_simp; ring

private lemma diffs (x y : ℝ) :
    ‖unitPhase (x+y) - unitPhase x‖ ≤ 2*π*|y| ∧
    ‖unitPhase (x+y) - unitPhase x + (unitPhase (x + -y) - unitPhase x)‖ ≤ (2*π*y)^2 := by
  constructor
  · have hh := phase_diff (2*π*(x+y)) (2*π*x)
    rw [show 2*π*(x+y)-2*π*x = 2*π*y by ring,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at hh
    exact hh
  · have he : unitPhase y * unitPhase (-y) = 1 := by rw [← phase_add]; simp
    rw [phase_add,phase_add x,show ∀ a b c : ℂ, b*c = 1 →
      a*b-a+(a*c-a) = -(a*(b-1)*(c-1)) by
        intro a b c h; linear_combination a*h]
    · rw [norm_neg,norm_mul,norm_mul,phase_norm,one_mul]
      have h (t : ℝ) : ‖unitPhase t - 1‖ ≤ |2*π*t| := by
        simpa [phase,unitPhase] using phase_diff (2*π*t) 0
      apply (mul_le_mul (h y) (h (-y)) (norm_nonneg _) (abs_nonneg _)).trans_eq
      rw [mul_neg,abs_neg,← pow_two,sq_abs]
    · exact he

set_option maxHeartbeats 600000 in
private lemma sum_diff_estimate (r : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (f : T → ℂ) (hf : ∀ n, ‖f n‖ ≤ c * (coeff₂ r n * size (cast n)))
    (hr : 0 < r) (hu : 4*r ≤ π) :
    ‖∑' n, f n‖ ≤ c * price r := by
  let g := fun n : Label => c * (exp (1-π/(2*r)) * exp (-taxi n))
  have hs : Summable g := (summable_taxi.mul_left (exp (1-π/(2*r)))).mul_left c
  have hg (n : Label) : 0 ≤ g n := by unfold g; positivity
  let j : T → Label := fun n => (n,0)
  have hj : Function.Injective j := fun _ _ h => congrArg Prod.fst h
  have hh (n) : ‖f n‖ ≤ g (j n) := (hf n).trans (mul_le_mul_of_nonneg_left
    (freq_small hr hu n) hc)
  have hsf : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) hh (hs.comp_injective hj)
  have hbound : (∑' n, ‖f n‖) ≤ ∑' n, g n :=
    hsf.tsum_le_tsum_of_inj j hj (fun n _ => hg n) hh hs
  have heq : ∑' n, g n = c * price r := by
    unfold g
    rw [tsum_mul_left,tsum_mul_left]
    rfl
  exact (norm_tsum_le_tsum_norm hsf).trans (hbound.trans_eq heq)

lemma price_bounds (hr : 0 < r) (hu : 4*r ≤ π) (x y : V) :
    ‖series₂ r (x+y)-series₂ r x‖ ≤ 2*π*√(size y)*price r ∧
    ‖series₂ r (x+y)-series₂ r x + (series₂ r (x+ -y)-series₂ r x)‖ ≤
      (2*π)^2 * size y * price r := by
  have hs (x) := (series₂_eq hr (show r ≤ π by linarith) x).1
  let d := fun z n => term₂ r (x+z) n - term₂ r x n
  have he (z : V) (n) : d z n = coeff₂ r n *
      (unitPhase (dot (cast n) x + dot (cast n) z) - unitPhase (dot (cast n) x)) := by
    rw [show dot (cast n) x + dot (cast n) z = dot (cast n) (x+z) by simp [dot]; ring,mul_sub]
    rfl
  have hn (n) : 0 ≤ coeff₂ r n := by unfold coeff₂ coeff; positivity
  have hy := size_nonneg y
  have hb (n) : dot (cast n) y ^ 2 ≤ size (cast n)*size y := by
    simpa [size,Orientation.sq,dot,pow_two] using sq_dot_le (cast n) y
  unfold series₂
  rw [← (hs _).tsum_sub (hs x),← (hs _).tsum_sub (hs x),
    ← ((hs _).sub (hs x)).tsum_add ((hs _).sub (hs x))]
  constructor
  · apply sum_diff_estimate r (by positivity) (d y) _ hr hu
    intro n
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n)]
    apply (mul_le_mul_of_nonneg_left (diffs _ _).1 (hn n)).trans
    have hd : size (cast n) ≤ size (cast n)^2 := by
      by_cases h : n = 0
      · simp [h,size,cast]
      have ha : 1 ≤ size (cast n) := by
        have ht := add_le_add (int_abs_square n.1) (int_abs_square n.2)
        have h₁ : 1 ≤ |n.1| + |n.2| := by
          simp [Prod.ext_iff] at h
          simp only [abs_eq_max_neg]
          omega
        rw [Int.norm_eq_abs,Int.norm_eq_abs] at ht
        exact (show (1:ℝ) ≤ |(n.1:ℝ)| + |(n.2:ℝ)| by exact_mod_cast h₁).trans ht
      nlinarith
    have hl : |dot (cast n) y| ≤ size (cast n)*√(size y) := by
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (size_nonneg _) (sqrt_nonneg _))).mp
      rw [sq_abs,mul_pow,Real.sq_sqrt hy]
      exact (hb n).trans (mul_le_mul_of_nonneg_right hd hy)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity :
      0 ≤ 2*π)) (hn n)).trans_eq
    ring
  · apply sum_diff_estimate r (by positivity) (fun n => d y n + d (-y) n) _ hr hu
    intro n
    rw [he,he,← mul_add,show dot (cast n) (-y) = -dot (cast n) y by simp [dot]; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n)]
    apply (mul_le_mul_of_nonneg_left (diffs _ _).2 (hn n)).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb n)
      (sq_nonneg (2*π))) (hn n)).trans_eq
    ring

end Melting.Fine.Strain
