import Orientation.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The tube estimate in §4.2. Spatial coordinates are in the lattice basis, tilt
parameters in the dual basis. The far tail uses only a real point mass bound. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

abbrev CV := ℂ × ℂ
def realPart (z : CV) : V := (z.1.re, z.2.re)
def liftR (x : V) : CV := (x.1, x.2)
def pair (z : CV) (x : V) := z.1 * x.1 + z.2 * x.2
def proj (z : CV) := liftR (realPart z)

lemma pair_bound (z : CV) (x : V) : ‖pair z x‖ ≤ 2 * ‖z‖ * ‖x‖ := by
  unfold pair
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,two_mul,add_mul]
  exact add_le_add (mul_le_mul (norm_fst_le z) (norm_fst_le x) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le z) (norm_snd_le x) (norm_nonneg _) (norm_nonneg _))

lemma proj_pair (z : CV) (x : V) : (pair (proj z) x).re = (pair z x).re := by
  simp [proj,liftR,realPart,pair]

/-- The centered log moment generating function multiplied by the sample size. -/
def remLog (n : ℝ) (L : CV → ℂ) (q : V) (g h : CV) :=
  (n : ℂ) * (L h - L g) - pair (h-g) q

def tilted (n w : ℝ) (b : V) (L : CV → ℂ) (h : CV) :=
  (w : ℂ) * Complex.exp (pair h b - n * L h)

/-- 1+u, after cancelling the two h·q terms in the Legendre transform.
A is the logarithm of the Gaussian prefactor a. -/
def ratio (n w : ℝ) (b : V) (L A : CV → ℂ) (h : CV) :=
  (n : ℂ) * tilted n w b L h * Complex.exp (-A h)

lemma recenter (n w : ℝ) (b q : V) (L A : CV → ℂ) (g h : CV) :
    ratio n w b L A h = ratio n w b L A g *
      Complex.exp (pair (h-g) (b-q) - remLog n L q g h - (A h - A g)) := by
  unfold ratio tilted remLog
  simp only [mul_assoc, ← Complex.exp_add]
  congr 3
  simp [pair]
  ring

/-- Comparing at Re h avoids any growth in b, even when the real center is unbounded. -/
lemma ratio_modulus (n w : ℝ) (b q : V) (L A : CV → ℂ) (g h : CV) :
    ‖ratio n w b L A h‖ = |n| * ‖tilted n w b L (proj h)‖ *
      exp ((remLog n L q g (proj h)).re - (remLog n L q g h).re - (A h).re) := by
  have eq : (pair (proj h - g) q).re = (pair (h - g) q).re := by
    simp [pair,proj,liftR,realPart]
  simp only [ratio,tilted,remLog,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_exp,Complex.sub_re,Complex.neg_re,eq,proj_pair]
  simp only [mul_assoc,← exp_add]
  congr 3
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.sub_re]
  ring

private lemma near (x z : ℂ) (C n d : ℝ) (hC : 0 < C) (hn : 1 ≤ n) (hd : 0 ≤ d)
    (h : d ≤ n) (hx : ‖x-1‖ ≤ C / n * (1+d^2))
    (hz : ‖z‖ ≤ (2*C*d + C + C) / n) :
    ‖x * Complex.exp z - 1‖ ≤ (6*C*exp (4*C)) / n * (1+d^2) := by
  have hn' : 0 < n := by linarith
  have he : exp ‖z‖ ≤ exp (4*C) := by
    apply exp_le_exp.mpr
    apply hz.trans
    rw [div_le_iff₀ hn']
    nlinarith
  have he' : ‖Complex.exp z‖ ≤ exp (4*C) := by
    rw [Complex.norm_exp]
    exact (exp_le_exp.mpr (Complex.re_le_norm _)).trans he
  have he₁ : ‖Complex.exp z - 1‖ ≤ ‖z‖ * exp ‖z‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  rw [show x * Complex.exp z - 1 = (x-1)*Complex.exp z + (Complex.exp z - 1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply (add_le_add (mul_le_mul hx he' (norm_nonneg _) (by positivity))
    (he₁.trans (mul_le_mul hz he (by positivity) (by positivity)))).trans
  field_simp
  nlinarith [sq_nonneg (d-1)]

def tubeConst (C : ℝ) := max (6*C*exp (4*C)) (exp (3*C)+1)

/-- Pointwise complex extension of the real local limit estimate.
Only first-order control of the inverse tilt and a quadratic cumulant remainder
are needed. The constants need no dependence on Re q, b or n. -/
theorem complex_local_limit {C n w : ℝ} {b q : V} {g h : CV} {L A : CV → ℂ}
    (hC : 0 < C) (hn : 1 ≤ n)
    (hreal : ‖ratio n w b L A g - 1‖ ≤ C / n * (1 + ‖b-q‖^2))
    (hmass : ‖tilted n w b L (proj h)‖ ≤ 1)
    (hh : ‖h-g‖ ≤ C/n) (ha : ‖A h - A g‖ ≤ C/n) (ha' : -(A h).re ≤ C)
    (hr : ‖remLog n L q g h‖ ≤ C/n) (hr' : ‖remLog n L q g (proj h)‖ ≤ C/n) :
    ‖ratio n w b L A h - 1‖ ≤ tubeConst C / n * (1 + ‖b-q‖^2) := by
  have hn' : 0 < n := by linarith
  rcases le_total ‖b-q‖ n with hd | hd
  · rw [recenter n w b q L A g h]
    refine (near _ _ C n ‖b-q‖ hC hn (norm_nonneg _) hd hreal ?_).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hn'.le)
        (by positivity))
    apply (norm_sub_le _ _).trans
    apply (add_le_add ((norm_sub_le _ _).trans (add_le_add ((pair_bound _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num))
        (norm_nonneg _))) hr)) ha).trans
    exact le_of_eq (by ring)
  have hc : C/n ≤ C := div_le_self hC.le hn
  have he : (remLog n L q g (proj h)).re - (remLog n L q g h).re - (A h).re ≤ 3*C := by
    linarith only [ha', (Complex.re_le_norm _).trans (hr'.trans hc),
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (hr.trans hc))).1]
  apply (norm_sub_le _ _).trans
  rw [norm_one, ratio_modulus n w b q L A g h,abs_of_pos hn']
  apply (add_le_add_left (mul_le_mul (mul_le_mul_of_nonneg_left hmass hn'.le)
    (exp_le_exp.mpr he) (by positivity) (by positivity)) 1).trans
  rw [mul_one]
  calc
    _ ≤ (exp (3*C)+1)*n := by nlinarith
    _ ≤ tubeConst C * n := mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hn',mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by unfold tubeConst; positivity)

end Melting.Upper
