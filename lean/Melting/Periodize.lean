import Melting.FlowEstimate
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! The comparison can use the diagonal form in lattice coordinates on
Γ and the angular integer, so the elementary transform is scalar. -/
noncomputable section
open Orientation Real
namespace Melting.Hot

def unitPhase (x : ℝ) := Complex.exp (((2*π*x:ℝ) : ℂ) * Complex.I)
def direct (r F x : ℝ) (n : ℤ) :=
  (exp (-π*r*((n:ℝ)+x)^2) : ℂ) * unitPhase (F*(n+x))
def coeff (r F : ℝ) (n : ℤ) := exp (-π/r*((n:ℝ)-F)^2)
def pref (r : ℝ) := 1 / (r:ℂ) ^ (1/2 : ℂ)

theorem periodize {r : ℝ} (hr : 0 < r) (F x : ℝ) :
    (∑' n : ℤ, direct r F x n) =
      pref r * ∑' n : ℤ, (coeff r F n : ℂ) * unitPhase (n*x) := by
  let b : ℂ := -r*x + Complex.I*F
  let d : ℂ := -π*r*x^2 + 2*π*Complex.I*F*x
  have he (n : ℤ) : direct r F x n =
      Complex.exp d * Complex.exp (-π*(r:ℂ)*n^2 + 2*π*b*n) := by
    unfold direct unitPhase b d
    rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
    congr 1; push_cast; ring
  have hI : Complex.I*b = -(r:ℂ)*x*Complex.I-F := by
    unfold b; ring_nf; rw [Complex.I_sq]; ring
  have hf (n : ℤ) : (coeff r F n : ℂ) * unitPhase (n*x) =
      Complex.exp d * Complex.exp (-π/(r:ℂ)*(n+Complex.I*b)^2) := by
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold coeff unitPhase d
    rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,hI]
    congr 1; push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [he,hf,tsum_mul_left]
  rw [Complex.tsum_exp_neg_quadratic (by simpa using hr : 0 < (r:ℂ).re) b]
  unfold pref; ring

abbrev Label := T × ℤ
abbrev Offset := V × ℝ
def threeCoeff (r : ℝ) (F : Offset) (z : Label) :=
  coeff r F.1.1 z.1.1 * coeff r F.1.2 z.1.2 * coeff r F.2 z.2

def taxi (z : Label) := taxicab z.1 + ‖z.2‖
def shiftInt (F : Offset) : Label := ((⌊F.1.1⌋,⌊F.1.2⌋),⌊F.2⌋)

lemma summable_taxi : Summable (fun z => exp (-taxi z)) := by
  have h₁ : Summable fun m : T => exp (-taxicab m) := by
    have h := latticeTail
    rw [MeasureTheory.integrable_count_iff] at h
    simpa [Real.norm_eq_abs,abs_of_pos,exp_pos] using h
  have h₂ : Summable fun n : ℤ => exp (-‖n‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [Int.norm_eq_abs] using Real.summable_exp_neg_nat
  simpa [taxi,neg_add,exp_add,mul_comm] using
    h₁.mul_of_nonneg h₂ (fun _ => exp_nonneg _) (fun _ => exp_nonneg _)

lemma coeff_le {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) (x : ℝ) (m : ℤ) :
    coeff r x m ≤ exp (2 - ‖m-⌊x⌋‖) := by
  unfold coeff
  rw [exp_le_exp,neg_div,neg_mul,Int.norm_eq_abs,Int.cast_sub]
  have h₀ : 1 ≤ π/r := (le_div_iff₀ hr).mpr (by simpa)
  have hh := mul_le_mul_of_nonneg_right h₀ (sq_nonneg ((m:ℝ)-x))
  have hu := Int.floor_le x
  have hl := Int.lt_floor_add_one x
  rw [le_sub_comm,abs_le]
  constructor <;> linarith only [hh,hu,hl,sq_nonneg ((m:ℝ)-x-1/2),sq_nonneg ((m:ℝ)-x+1/2)]

lemma marked_bound {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) (F : Offset) (z : Label) :
    threeCoeff r F z ≤ exp 6 * exp (-taxi (z-shiftInt F)) := by
  apply le_trans (mul_le_mul (mul_le_mul
    (coeff_le hr hr' F.1.1 z.1.1) (coeff_le hr hr' F.1.2 z.1.2)
    (exp_nonneg _) (exp_nonneg _)) (coeff_le hr hr' F.2 z.2) (exp_nonneg _) (by positivity))
  simp only [← exp_add,shiftInt,taxi,taxicab,Prod.fst_sub,Prod.snd_sub]
  exact le_of_eq (by congr 1; ring)

lemma int_abs_square (n : ℤ) : ‖n‖ ≤ (n:ℝ)^2 := by
  rw [Int.norm_eq_abs,← sq_abs]
  by_cases h : n = 0
  · simp [h]
  have hn : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |n| by have := abs_pos.mpr h; omega)
  nlinarith

lemma unmarked_bound {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) (z : Label) (hz : z ≠ 0) :
    threeCoeff r 0 z ≤ exp (1-π/r) * exp (-taxi z) := by
  have hT : taxi z ≤ (z.1.1:ℝ)^2 + (z.1.2:ℝ)^2 + (z.2:ℝ)^2 :=
    add_le_add (add_le_add (int_abs_square _) (int_abs_square _)) (int_abs_square _)
  have h₀ : 1 ≤ π/r := (le_div_iff₀ hr).mpr (by simpa)
  have hn : 1 ≤ taxi z := by
    rcases z with ⟨⟨a,b⟩,c⟩
    simp [taxi,taxicab,Int.norm_eq_abs]
    push_cast
    have h : 0 < |a| + |b| + |c| := lt_of_le_of_ne (by positivity) (by
      intro h
      obtain ⟨ha,hc⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)).mp h.symm
      obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp ha
      simp [abs_eq_zero.mp ha,abs_eq_zero.mp hb,abs_eq_zero.mp hc] at hz)
    exact_mod_cast (show (1:ℤ) ≤ |a| + |b| + |c| by omega)
  simp only [threeCoeff,coeff,Prod.fst_zero,Prod.snd_zero,sub_zero,
    ← exp_add,exp_le_exp,neg_div]
  linarith only [hT,mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr (hn.trans hT))]

end Melting.Hot
