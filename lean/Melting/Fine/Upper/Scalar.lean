import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! One-sided increment estimates, for the numerator and denominator
respectively. Capping the exponential makes large components harmless. -/
noncomputable section
open Real
namespace Melting.Fine.Upper

def cap (d x : ℝ) := exp (-d) + min 1 (exp (-d + 2*x))
def damp (a x : ℝ) := exp (-(x^2)/(4*a))

lemma cap_nn (d x) : 0 ≤ cap d x := by unfold cap; positivity
lemma damp_nn (a x) : 0 ≤ damp a x := exp_nonneg _
lemma cap_zero (d) : cap d 0 ≤ 2*exp (-d) := by
  unfold cap; rw [mul_zero,add_zero]; linarith [min_le_right (1:ℝ) (exp (-d))]
lemma damp_zero (a) : damp a 0 = 1 := by simp [damp]

lemma damp_cap {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    damp a (b-x)^2 ≤ cap (2*b-2*a) x := by
  rw [damp,← exp_nat_mul,cap]
  apply le_add_of_nonneg_of_le (exp_nonneg _) (le_min _ _)
  · rw [exp_le_one_iff]; push_cast
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  · rw [exp_le_exp]; push_cast
    field_simp
    linarith only [sq_nonneg (b-x-2*a)]

lemma damp_loss {a x y : ℝ} (ha : 1 ≤ a) :
    (2*damp a x - (damp a (x+y) + damp a (x-y))) / 2 ≤ y^2 * damp a x := by
  have hp : 0 < a := by linarith
  have h (z) : (1 + (-(x+z)^2+x^2)/(4*a))*damp a x ≤ damp a (x+z) := by
    rw [damp,damp,← le_div_iff₀ (exp_pos _),← exp_sub,← sub_div,sub_neg_eq_add,add_comm 1]
    exact add_one_le_exp _
  have hh := h (-y)
  rw [← sub_eq_add_neg] at hh
  have h₀ : y^2/(4*a) ≤ y^2 := div_le_self (sq_nonneg _) (by linarith)
  have he : (-(x+y)^2+x^2)/(4*a) + (-(x-y)^2+x^2)/(4*a) = -2*(y^2/(4*a)) := by ring
  linarith only [h y,hh,mul_le_mul_of_nonneg_right h₀ (damp_nn a x),
    congrArg (fun t => t*damp a x) he]

private lemma exp_pair (t : ℝ) : exp t + exp (-t) ≤ 2 + t^2 * exp (2*|t|) := by
  have he : exp t + exp (-t) - 2 = (exp (t/2) - exp (-(t/2)))^2 := by
    rw [sub_sq,← exp_nat_mul,← exp_nat_mul,mul_assoc,← exp_add]
    push_cast
    rw [show 2*(t/2) = t by ring,show 2* -(t/2) = -t by ring]
    simp; ring
  have hu (u v : ℝ) (hu : u ≤ |t|) (hv : u-v ≤ |t|) :
      exp u - exp v ≤ exp |t| * |t| := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (v-u)) (exp_nonneg u)
    rw [← exp_add,add_sub_cancel] at h
    linarith only [h,mul_le_mul_of_nonneg_left hv (exp_nonneg u),
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) (abs_nonneg t)]
  have ht : |exp (t/2) - exp (-(t/2))| ≤ exp |t| * |t| := by
    rw [abs_sub_le_iff]
    constructor <;> apply hu <;> linarith [le_abs_self t,neg_le_abs t]
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,mul_pow,← exp_nat_mul,sq_abs] at hh
  push_cast at hh
  linarith only [hh,he]

lemma cap_loss (d x y : ℝ) :
    ((cap d (x+y) + cap d (x-y)) - 2*cap d x)/2 ≤
      2*y^2 * exp (4*|y|) * cap d x := by
  let u := -d+2*x
  have he : -d+2*(x+y) = u+2*y := by unfold u; ring
  have hf : -d+2*(x-y) = u+ -(2*y) := by unfold u; ring
  unfold cap
  rw [he,hf,exp_add u (2*y),exp_add u (-(2*y)),show -d+2*x = u from rfl]
  rcases le_total 1 (exp u) with h|h
  · rw [min_eq_left h]
    refine le_trans ?_ (show 0 ≤ 2*y^2 * exp (4*|y|) * (exp (-d)+1) by positivity)
    linarith only [min_le_left 1 (exp u * exp (2*y)),min_le_left 1 (exp u * exp (-(2*y)))]
  rw [min_eq_right h]
  have hp := exp_pair (2*y)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),show 2*(2*|y|) = 4*|y| by ring] at hp
  linarith only [min_le_right (1:ℝ) (exp u * exp (2*y)),
    min_le_right (1:ℝ) (exp u * exp (-(2*y))),
    mul_le_mul_of_nonneg_left hp (exp_nonneg u),
    show 0 ≤ y^2*exp (4*|y|)*exp (-d) by positivity]

def Diff (rev : Bool) (f : ℝ → ℝ) (x y : ℝ) :=
  if rev then (2*f x - (f (x+y)+f (x-y)))/2 else ((f (x+y)+f (x-y))-2*f x)/2

lemma small_step {a d K x y B : ℝ} (ha : 1 ≤ a)
    (hb : 0 ≤ B) (hy : |y| ≤ K*B) (hk : K ≤ 1 ∨ d ≤ B)
    (rev : Bool) :
    let f := if rev then damp a else cap d
    Diff rev f x y ≤ K^2 * exp (8*B) * f x := by
  intro f
  have ht : 2*y^2 ≤ K^2 * exp (4*B) := by
    have hp : 2*B^2 ≤ exp (4*B) := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*B+1) (add_one_le_exp (2*B)) 2
      rw [← exp_nat_mul] at hh
      norm_num [← mul_assoc] at hh
      nlinarith
    have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs,mul_pow] at h
    linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg K),h]
  cases rev
  · change _ ≤ _ * cap d x
    rcases le_or_gt K 1 with h|h
    · apply (cap_loss d x y).trans
      apply mul_le_mul_of_nonneg_right _ (cap_nn _ _)
      exact (mul_le_mul ht (exp_monotone (by linarith [mul_le_mul_of_nonneg_right h hb] :
        4*|y| ≤ 4*B)) (exp_nonneg _) (by positivity)).trans_eq
        (by rw [mul_assoc,← exp_add]; ring_nf)
    · have hd := hk.resolve_left h.not_ge
      have ht : 1 ≤ K^2 * exp (8*B) * exp (-d) := by
        rw [mul_assoc,← exp_add]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.le) (one_le_exp_iff.mpr (by linarith))
      apply le_trans _ (ht.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (show 0 ≤ min 1 (exp (-d+2*x)) by positivity)) (by positivity)))
      simp only [Diff,Bool.false_eq_true,↓reduceIte,f,cap]
      linarith only [min_le_left 1 (exp (-d+2*(x+y))),min_le_left 1 (exp (-d+2*(x-y))),
        show 0 ≤ min 1 (exp (-d+2*x)) by positivity]
  · apply (damp_loss ha).trans
    exact mul_le_mul_of_nonneg_right ((show y^2 ≤ K^2 * exp (4*B) by linarith [sq_nonneg y]).trans
      (mul_le_mul_of_nonneg_left (exp_monotone (by linarith)) (sq_nonneg _))) (damp_nn _ _)

end Melting.Fine.Upper
