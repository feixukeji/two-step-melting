import Melting.Fine.Scalar.Bellman

/-! One-step comparison with the logarithm of the exact convolution.
The bound is cubic in the increment, for fixed finite volume. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace Melting.Fine.Scalar

variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B t r : ℝ} {F : Jet E}

lemma scalar_exp {x : ℝ} (hx : |x| ≤ 1) :
    |exp x - 1 - (x + x^2/2)| ≤ |x|^3 := by
  have h := Real.exp_bound hx (by decide : 0 < (3:ℕ))
  norm_num [sum_range_succ,Nat.factorial] at h
  rw [show exp x - 1 - (x + x^2/2) = exp x - (1+x+x^2/2) by ring]
  exact h.trans (by nlinarith [pow_nonneg (abs_nonneg x) 3])

lemma exp_error {d l C : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1)
    (hc : 0 ≤ C) (hu : 2*C*r ≤ 1) (hl : |l| ≤ C*r) (hd : |d-l| ≤ C*r^2) :
    |exp d - 1 - (d + l^2/2)| ≤ ((2*C)^3 + 2*C^2)*r^3 := by
  have ht : |d| ≤ 2*C*r := by
    linarith only [abs_sub_abs_le_abs_sub d l,hl,hd,
      mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith) hc]
  have hp : |d+l| ≤ 4*C*r := by linarith only [abs_add_le d l,ht,hl,mul_nonneg hc hr]
  have hq : |d^2 - l^2| ≤ C*r^2 * (4*C*r) := by
    rw [sq_sub_sq,abs_mul,mul_comm]
    exact mul_le_mul hd hp (abs_nonneg _) (by positivity)
  have he := (scalar_exp (ht.trans hu)).trans (pow_le_pow_left₀ (abs_nonneg d) ht 3)
  rw [abs_le] at he hq ⊢
  constructor <;> linarith only [he,hq]

lemma Regular.top_grad (h : Regular B t F) (x y : E) : ‖F.grad x-F.grad y‖ ≤ ‖x-y‖ :=
  (le_mul_of_one_le_left (norm_nonneg _) (by linarith [h.hi] : 1 ≤ 4-t)).trans (h.lip x y)

lemma Regular.small (h : Regular B t F) (_hr : 0 ≤ r) (x y : E) (hd : ‖x-y‖ ≤ r*B) :
    |F.val x - F.val y - ⟪F.grad y,x-y⟫| ≤ exp 4 * B^2 * r^2 := by
  apply (h.taylor x y).trans
  rw [mul_assoc,← mul_pow,mul_comm B r]
  exact mul_le_mul (exp_le_exp.mpr (by linarith [h.hi]))
    (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg _) (exp_nonneg _)

namespace Noise
variable (N : Noise I E)

def errConst (B : ℝ) := (6*exp 4 + 10)*B^2
def remainder (B : ℝ) := exp B * (((2*errConst B)^3 + 2*(errConst B)^2) + exp 4*B^2)

lemma step_size (h : Regular B t F) (hr : 0 ≤ r) (hs : r ≤ 1)
    (hξ : ∀ i, ‖N.ξ i‖ ≤ B) (x u : E) (hu : N.score r F x u = u) :
    ‖u‖ ≤ B ∧ ‖u-F.grad x‖ ≤ 2*r*B ∧ ∀ i, ‖N.node r x u i - x‖ ≤ 2*r*B := by
  have h₁ : ‖u‖ ≤ B := by rw [← hu]; exact norm_avg_le fun i => h.size _
  have h₂ (i) : ‖N.node r x u i-x‖ ≤ 2*r*B := by
    rw [node,add_assoc,add_sub_cancel_left]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg (sq_nonneg _)]
    have hb : 0 ≤ B := (norm_nonneg _).trans h₁
    linarith only [mul_le_mul_of_nonneg_left (hξ i) hr,
      mul_le_mul (show r^2 ≤ r by nlinarith) ((N.contraction _).trans h₁) (norm_nonneg _) hr]
  refine ⟨h₁,?_,h₂⟩
  rw [← hu]
  change ‖avg _ - _‖ ≤ _
  rw [← avg_const (I := I) (F.grad x)]
  exact avg_dist fun i => (h.top_grad _ _).trans (h₂ i)

def delta (r : ℝ) (F : Jet E) (x u : E) (i : I) :=
  F.val (x+r • N.ξ i) - N.bill r F x u

lemma step_mean (h : Regular B t F) (x u : E) (hu : N.score r F x u = u) :
    |avg (N.delta r F x u) + r^2/2*⟪u,N.T u⟫| ≤ exp 4*B^2*r^4 := by
  have hb : ‖u‖ ≤ B := by rw [← hu]; exact norm_avg_le fun _ => h.size _
  have he : |avg (fun i => F.val (x+r • N.ξ i) - F.val (N.node r x u i) -
      ⟪F.grad (N.node r x u i),-(r^2 • N.T u)⟫)| ≤ exp 4*B^2*r^4 := by
    apply abs_avg_le
    intro i
    have he : x+r • N.ξ i - N.node r x u i = -(r^2 • N.T u) := by unfold node; abel
    rw [← he,show r^4 = (r^2)^2 by ring]
    apply h.small (sq_nonneg _)
    rw [he,norm_neg,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((N.contraction _).trans hb) (sq_nonneg _)
  rw [avg_sub,avg_sub,avg_inner,show avg (fun i => F.grad (N.node r x u i)) = u from hu,
    inner_neg_right,real_inner_smul_right] at he
  unfold delta bill
  rw [avg_sub,avg_const]
  convert he using 2
  ring

lemma step_linear (h : Regular B t F) (hr : 0 ≤ r) (hs : r ≤ 1)
    (hξ : ∀ i, ‖N.ξ i‖ ≤ B) (x u : E) (hu : N.score r F x u = u) (i : I) :
    |r*⟪u,N.ξ i⟫| ≤ errConst B*r ∧
    |N.delta r F x u i - r*⟪u,N.ξ i⟫| ≤ errConst B*r^2 := by
  obtain ⟨hb,_,hn⟩ := N.step_size h hr hs hξ x u hu
  have hB : 0 ≤ B := (norm_nonneg _).trans hb
  have h₁ : |⟪u,N.ξ i⟫| ≤ B*B :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hb (hξ i) (norm_nonneg _) hB)
  have hp : B*B ≤ errConst B := by
    unfold errConst; nlinarith only [mul_nonneg (exp_nonneg 4) (sq_nonneg B),sq_nonneg B]
  refine ⟨?_,?_⟩
  · rw [abs_mul,abs_of_nonneg hr,mul_comm]
    exact mul_le_mul_of_nonneg_right (h₁.trans hp) hr
  have h₂ : |avg (fun j => N.delta r F x u i -
      ⟪F.grad (N.node r x u j),r • N.ξ i⟫ - (F.val (N.node r x u j) - N.bill r F x u)
      + r*⟪F.grad x,N.ξ j⟫)| ≤ (6*exp 4+8)*B^2*r^2 := by
    apply abs_avg_le
    intro j
    have ht := h.small hr (x+r • N.ξ i) x (by
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (hξ i) hr)
    rw [add_sub_cancel_left] at ht
    have hq : |⟪F.grad x - F.grad (N.node r x u j),r • N.ξ i⟫| ≤ 2*r*B*(r*B) := by
      apply (abs_real_inner_le_norm _ _).trans
      rw [norm_sub_rev,norm_smul,Real.norm_of_nonneg hr]
      exact mul_le_mul ((h.top_grad _ _).trans (hn _)) (mul_le_mul_of_nonneg_left (hξ i) hr)
        (by positivity) (by positivity)
    rw [inner_sub_left] at hq
    have hv := h.small (show 0 ≤ 2*r by positivity) (N.node r x u j) x (hn j)
    rw [show N.node r x u j - x = r • N.ξ j + r^2 • N.T u by unfold node; abel,
      inner_add_right,real_inner_smul_right,real_inner_smul_right] at hv
    have ha : |⟪F.grad x,N.T u⟫| ≤ B*B :=
      (N.bilinear _ _).trans (mul_le_mul (h.size _) hb (norm_nonneg _) hB)
    have hl := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (sq_nonneg r)
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 (sq_nonneg r)
    rw [abs_le,real_inner_smul_right] at ht
    rw [abs_le,real_inner_smul_right,real_inner_smul_right] at hq
    unfold delta
    have hne := mul_nonneg (mul_nonneg (exp_nonneg 4) (sq_nonneg B)) (sq_nonneg r)
    have hnr := mul_nonneg (sq_nonneg B) (sq_nonneg r)
    rw [abs_le] at hv
    rw [abs_le,real_inner_smul_right]; constructor <;> linarith only [ht,hq,hv,hl,hh,hne,hnr]
  rw [avg_add,avg_mul,inner_avg,N.centered,inner_zero_right,mul_zero,add_zero,
    avg_sub,avg_sub,avg_const,avg_inner,show avg (fun j => F.grad (N.node r x u j)) = u from hu,
    real_inner_smul_right,avg_sub,avg_const] at h₂
  have hv := (N.variance_bound u).trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  unfold bill at h₂
  rw [abs_le] at h₂ ⊢
  unfold errConst
  constructor <;> linarith only [h₂,mul_le_mul_of_nonneg_left hv (sq_nonneg r),
    mul_nonneg (sq_nonneg r) (N.variance u),mul_nonneg (sq_nonneg r) (sq_nonneg B)]

end Noise
end Melting.Fine.Scalar
