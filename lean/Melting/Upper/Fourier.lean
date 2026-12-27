import Melting.Upper.Powers
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Uniform lattice inversion in two dimensions, in the lattice coordinates.
We use the dual parallelogram. The normalization of the Gaussian is kept
as a full plane integral, in the same coordinates as the inversion. -/
noncomputable section
open Orientation MeasureTheory Real
namespace Melting.Upper

def gauss (c : ℝ) (k : V) := exp (-c * ‖k‖^2)
def leading (Q : V → ℝ) (k : V) := exp (-Q k)
def integrand (φ : V → ℂ) (n : ℕ) (d k : V) := (φ k ^ n * phase (dot k d)).re

structure FourierBounds (c C : ℝ) (φ : V → ℂ) (Q : V → ℝ) : Prop where
  pos : 0 < c
  nonneg : 0 ≤ C
  cont : Continuous φ
  measQ : Measurable Q
  quad : ∀ t : ℝ, ∀ k, Q (t • k) = t^2 * Q k
  lower : ∀ k, c * ‖k‖^2 ≤ Q k
  gap : ∀ k ∈ bz, ‖φ k‖ ≤ gauss c k
  imag : ∀ k ∈ bz, |(φ k).im| ≤ C * ‖k‖^3 * gauss c k
  real : ∀ k ∈ bz, |(φ k).re - leading Q k| ≤ C * ‖k‖^4 * gauss c k

lemma gauss_integrable {c : ℝ} (hc : 0 < c) : Integrable (gauss c) := by
  have h := integrable_exp_neg_mul_sq (half_pos hc)
  refine (h.mul_prod h).mono' (by unfold gauss; fun_prop) (Filter.Eventually.of_forall fun k => ?_)
  rw [gauss,Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add,exp_le_exp]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le k) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le k) 2
  rw [Real.norm_eq_abs,sq_abs] at h₁ h₂
  nlinarith

lemma dot_abs (k d : V) : |dot k d| ≤ 2 * ‖k‖ * ‖d‖ := by
  rw [dot, two_mul,add_mul]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,← Real.norm_eq_abs]
  exact add_le_add (mul_le_mul (norm_fst_le k) (norm_fst_le d) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le k) (norm_snd_le d) (norm_nonneg _) (norm_nonneg _))

def loss (c : ℝ) (j : ℕ) := (j.factorial:ℝ) / (c/2)^j

lemma absorb {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (j : ℕ) :
    s^j * exp (-c*s) ≤ loss c j * exp (-(c/2)*s) := by
  have h := pow_div_factorial_le_exp (c/2*s) (by positivity) j
  rw [div_le_iff₀ (by positivity),mul_pow] at h
  rw [show -c*s = -(c/2)*s - c/2*s by ring,exp_sub,← mul_div_assoc,div_le_iff₀ (by positivity),
    loss,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (exp_nonneg (-(c/2)*s))]

def errConst (c C : ℝ) := 4*loss c 1 + C*loss c 2 + 2*C^2*loss c 3

private lemma absorb_all {c C r x d : ℝ} {n : ℕ} (hc : 0 < c) (hC : 0 ≤ C)
    (hx : |x| ≤ 2*r*d) :
    (n:ℝ) * ((x^2 + n*(C*r^4) + 2*(n:ℝ)^2*(C*r^3)^2)* exp (-c*r^2)^n) ≤
      (1+d^2)*errConst c C * exp (-(c/2)*(n*r^2)) := by
  let s : ℝ := n*r^2
  have hs : 0 ≤ s := by unfold s; positivity
  have h : x^2 ≤ (2*r*d)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [← exp_nat_mul,show (n:ℝ)*(-c*r^2) = -c*s by unfold s; ring,← mul_assoc]
  calc
    _ ≤ ((4*d^2)*s^1 + C*s^2 + 2*C^2*s^3)*exp (-c*s) := by
      apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
      unfold s
      linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]
    _ ≤ (4*d^2*loss c 1 + C*loss c 2 + 2*C^2*loss c 3)*exp (-(c/2)*s) := by
      linarith only [mul_le_mul_of_nonneg_left (absorb hc hs 1) (show 0 ≤ 4*d^2 by positivity),
        mul_le_mul_of_nonneg_left (absorb hc hs 2) hC,
        mul_le_mul_of_nonneg_left (absorb hc hs 3) (show 0 ≤ 2*C^2 by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
      unfold errConst
      rw [add_mul,one_mul]
      have h₁ : 0 ≤ loss c 1 := by unfold loss; positivity
      have h₂ : 0 ≤ loss c 2 := by unfold loss; positivity
      have h₃ : 0 ≤ loss c 3 := by unfold loss; positivity
      linarith only [h₁,show 0 ≤ d^2*(C*loss c 2+2*C^2*loss c 3) by positivity]

lemma outside {k : V} (hk : k ∉ bz) : 1 ≤ ‖k‖^2 := by
  have h : 1 ≤ ‖k‖ := by
    by_contra! h
    have h₁ := lt_trans ((norm_fst_le k).trans_lt h) (show 1 < π by linarith [pi_gt_three])
    have h₂ := lt_trans ((norm_snd_le k).trans_lt h) (show 1 < π by linarith [pi_gt_three])
    rw [Real.norm_eq_abs,abs_lt] at h₁ h₂
    exact hk ⟨⟨h₁.1.le,h₁.2⟩,⟨h₂.1.le,h₂.2⟩⟩
  nlinarith

variable {c C : ℝ} {φ : V → ℂ} {Q : V → ℝ}

lemma FourierBounds.point (H : FourierBounds c C φ Q) (n : ℕ) (d k : V) :
    ‖(n:ℝ) * (bz.indicator (integrand φ n d) k - leading Q (√n • k))‖ ≤
      ((1+‖d‖^2)*errConst c C) * gauss (c/2) (√n • k) := by
  have hC := H.nonneg
  have hc := H.pos
  have hg : |leading Q k| ≤ gauss c k := by
    rw [leading,abs_of_pos (exp_pos _),gauss,exp_le_exp,neg_mul]
    exact neg_le_neg (H.lower k)
  rw [norm_mul, Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,
    show leading Q (√n • k) = (leading Q k)^n by
      rw [leading,H.quad,Real.sq_sqrt (Nat.cast_nonneg _),leading,← exp_nat_mul,mul_neg],
    gauss,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  by_cases hk : k ∈ bz
  · rw [Set.indicator_of_mem hk]
    exact (mul_le_mul_of_nonneg_left (phase_error _ _ _ _ _ (dot k d)
      (exp_nonneg _) (by positivity) (by positivity) (H.gap k hk) hg
      (H.imag k hk) (H.real k hk) n) (Nat.cast_nonneg _)).trans
      (absorb_all hc hC (dot_abs k d))
  rw [Set.indicator_of_notMem hk,zero_sub,abs_neg,abs_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hg n)
    (Nat.cast_nonneg _)).trans
  rw [gauss,← exp_nat_mul,show (n:ℝ)*(-c*‖k‖^2) = -c*(n*‖k‖^2) by ring]
  have hn : (n:ℝ) ≤ (n*‖k‖^2 : ℝ)^1 := by
    rw [pow_one]
    exact le_mul_of_one_le_right (by positivity) (outside hk)
  apply ((mul_le_mul_of_nonneg_right hn (exp_nonneg _)).trans
    (absorb hc (by positivity) 1)).trans
  apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
  apply le_trans _ (le_mul_of_one_le_left (show 0 ≤ errConst c C by unfold errConst loss; positivity)
    (show 1 ≤ 1+‖d‖^2 by simp))
  unfold errConst
  linarith only [show 0 ≤ loss c 1 by unfold loss; positivity,
    show 0 ≤ C * loss c 2 by unfold loss; positivity,
    show 0 ≤ 2 * C^2 * loss c 3 by unfold loss; positivity]

def rawError (c C : ℝ) := errConst c C * ∫ k, gauss (c/2) k

lemma FourierBounds.int_leading (H : FourierBounds c C φ Q) : Integrable (leading Q) := by
  exact (gauss_integrable H.pos).mono' (H.measQ.neg.exp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k => by
      rw [leading,Real.norm_eq_abs,abs_of_pos (exp_pos _),gauss,exp_le_exp,neg_mul]
      exact neg_le_neg (H.lower k))

lemma scale (f : V → ℝ) (n : ℕ) :
    (∫ k, f (√n • k)) = (n:ℝ)⁻¹ * ∫ k, f k := by
  rw [Measure.integral_comp_smul_of_nonneg volume f _ (hR := sqrt_nonneg _),
    Module.finrank_prod, Module.finrank_self, show 1+1 = (2:ℕ) by decide,
    sq_sqrt (Nat.cast_nonneg _), smul_eq_mul]

/-- The unnormalized inversion remainder, uniformly in the displacement d. -/
theorem FourierBounds.local_limit (H : FourierBounds c C φ Q) {n : ℕ} (hn : 0 < n) (d : V) :
    |(n:ℝ) * (∫ k in bz, integrand φ n d k) - ∫ k, leading Q k| ≤
      rawError c C / n * (1+‖d‖^2) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hi : Integrable (bz.indicator (integrand φ n d)) := by
    rw [integrable_indicator_iff (show MeasurableSet bz from measurableSet_Ico.prod measurableSet_Ico)]
    have hφ := H.cont
    have h : Continuous (integrand φ n d) := by unfold integrand dot phase; fun_prop
    exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  have hr := (Real.sqrt_pos.2 hp).ne'
  have h := norm_integral_le_of_norm_le
    (((gauss_integrable (half_pos H.pos)).comp_smul hr).const_mul ((1+‖d‖^2)*errConst c C))
    (Filter.Eventually.of_forall (H.point n d))
  rw [integral_const_mul,integral_sub hi (H.int_leading.comp_smul hr),
    integral_indicator (show MeasurableSet bz from measurableSet_Ico.prod measurableSet_Ico),scale,
    mul_sub,mul_inv_cancel_left₀ hp.ne',Real.norm_eq_abs,integral_const_mul,scale] at h
  apply h.trans
  unfold rawError
  exact le_of_eq (by ring)

end Melting.Upper
