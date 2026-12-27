import Melting.Upper.Jacobian
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform contraction estimates for the complex tilted mean equation.
Multiply by the centered partition function before solving. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

def tailExp (x : ℂ) := Complex.exp x - 1 - x

lemma tailExp_lipschitz {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖tailExp a - tailExp b‖ ≤ r*exp r*‖a-b‖ := by
  apply (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := tailExp) (f' := fun z => Complex.exp z - 1) _ _ (by simpa) (by simpa)
  · intro z _
    exact (((Complex.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id' z)).hasDerivWithinAt
  · intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    have he : ‖Complex.exp z - 1‖ ≤ ‖z‖ * exp ‖z‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
    exact he.trans (mul_le_mul hz (exp_monotone hz) (exp_nonneg _)
      ((norm_nonneg _).trans hz))

def remainderTerm (p : T → ℝ) (d w : CV) (i : T) : CV :=
  ((p i:ℂ) * tailExp (pair w (disp (bary p) i))) • (liftR (disp (bary p) i) - d)
def remainder (p : T → ℝ) (d w : CV) := ∑' i, remainderTerm p d w i

@[simp] lemma remainderTerm_zero (p : T → ℝ) (d : CV) (i : T) :
    remainderTerm p d 0 i = 0 := by simp [remainderTerm,tailExp,pair]
@[simp] lemma remainder_zero (p : T → ℝ) (d : CV) : remainder p d 0 = 0 := by simp [remainder]

variable {p : T → ℝ} {z : T} {m D r : ℝ} {u v d : CV}

private lemma pair_diff (u v : CV) (X : V) : pair u X - pair v X = pair (u-v) X := by
  simp [pair]; ring

private lemma tail_pair {X : V} {t : ℝ} (ht : ‖X‖ ≤ t) (hr : r ≤ 1)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖tailExp (pair u X) - tailExp (pair v X)‖ ≤
      exp (6*t) * (r*‖u-v‖) := by
  have ht' := (norm_nonneg _).trans ht
  have hr' := (norm_nonneg _).trans hu
  have hb (w : CV) (hw : ‖w‖ ≤ r) : ‖pair w X‖ ≤ 2*r*t :=
    (pair_bound _ _).trans (mul_le_mul (by gcongr) ht (norm_nonneg _) (by positivity))
  apply (tailExp_lipschitz (hb _ hu) (hb _ hv)).trans
  rw [pair_diff]
  have h1 : 2*r*t ≤ r*exp (2*t) := by
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (2*t)) hr',hr']
  have h2 : 2*r*t ≤ 2*t := by nlinarith
  have h3 : ‖pair (u-v) X‖ ≤ ‖u-v‖*exp (2*t) := by
    apply (pair_bound _ _).trans
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (2*t)]) (norm_nonneg _)
  apply (mul_le_mul (mul_le_mul h1 (exp_monotone h2) (exp_nonneg _) (by positivity)) h3
    (norm_nonneg _) (by positivity)).trans
  rw [show 6*t = (2:ℕ)*(2*t:ℝ)+2*t by norm_num; ring,exp_add,exp_nat_mul]
  exact le_of_eq (by ring)

lemma Envelope.remainder_diff (H : Envelope p z m D) (hd : ‖d‖ ≤ 1)
    (hr : r ≤ 1) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (i : T) :
    ‖remainderTerm p d u (i+z) - remainderTerm p d v (i+z)‖ ≤
      exp (D + 8*massBound D - taxicab i) * (r*‖u-v‖) := by
  let t := taxicab i + massBound D
  let X := disp (bary p) (i+z)
  have ht : ‖X‖ ≤ t := H.norm_disp i
  have hr' := (norm_nonneg _).trans hu
  have hb : ‖liftR X - d‖ ≤ exp t := by
    apply (norm_sub_le _ _).trans
    rw [norm_liftR]
    exact (add_le_add ht hd).trans (add_one_le_exp _)
  rw [remainderTerm,remainderTerm,← sub_smul,← mul_sub,norm_smul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (H.nonneg _)]
  apply (mul_le_mul (mul_le_mul (H.upper i) (tail_pair ht hr hu hv) (norm_nonneg _)
    (exp_nonneg _)) hb (norm_nonneg _) (by positivity)).trans
  rw [← mul_assoc,mul_right_comm _ (r*‖u-v‖),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr _) (by positivity)
  unfold t
  linarith only [taxi_pos i,massBound_pos D]

lemma Envelope.remainder_bound (H : Envelope p z m D) (hd : ‖d‖ ≤ 1) (hu : ‖u‖ ≤ 1) (i : T) :
    ‖remainderTerm p d u (i+z)‖ ≤ exp (D + 8*massBound D - taxicab i) := by
  have h := H.remainder_diff hd le_rfl hu (show ‖(0:CV)‖ ≤ 1 by simp) i
  rw [remainderTerm_zero,sub_zero,sub_zero,one_mul] at h
  exact h.trans (mul_le_of_le_one_right (exp_nonneg _) hu)

lemma Envelope.remainder_sum (H : Envelope p z m D) (hd : ‖d‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    HasSum (remainderTerm p d u) (remainder p d u) := by
  apply Summable.hasSum
  apply (Equiv.addRight z).summable_iff.mp
  exact (massBound_sum _).summable.of_norm_bounded (H.remainder_bound hd hu)

lemma Envelope.remainder_lipschitz (H : Envelope p z m D) (hd : ‖d‖ ≤ 1)
    (hr : r ≤ 1) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖remainder p d u - remainder p d v‖ ≤ momentBound D * (r*‖u-v‖) := by
  have hs := (H.remainder_sum hd (hu.trans hr)).sub (H.remainder_sum hd (hv.trans hr))
  exact ((Equiv.addRight z).hasSum_iff.mpr hs).norm_le_of_bounded
    ((massBound_sum _).mul_right _) (H.remainder_diff hd hr hu hv)

lemma Envelope.remainder_holo (H : Envelope p z m D) {s : Set ℂ} (hs : IsOpen s)
    {a b : ℂ → CV} (ha : DifferentiableOn ℂ a s) (hb : DifferentiableOn ℂ b s)
    (ha' : ∀ t ∈ s, ‖a t‖ ≤ 1) (hb' : ∀ t ∈ s, ‖b t‖ ≤ 1) :
    DifferentiableOn ℂ (fun t => remainder p (a t) (b t)) s := by
  have ht : (fun t => remainder p (a t) (b t)) =
      fun t => ∑' i, remainderTerm p (a t) (b t) (i+z) := by
    funext t
    exact ((Equiv.addRight z).tsum_eq (remainderTerm p (a t) (b t))).symm
  rw [ht]
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i t => remainderTerm p (a t) (b t) (i+z))
    (massBound_sum (D+8*massBound D)).summable ?_ hs
    (fun i t h => H.remainder_bound (ha' t h) (hb' t h) i)
  intro i
  unfold remainderTerm tailExp pair
  fun_prop

end Melting.Upper
