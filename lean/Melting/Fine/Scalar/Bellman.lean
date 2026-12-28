import Melting.Fine.Scalar.Mean

/-! Finite-step nonlinear Gaussian convolution. At each node the control
is defined by a contraction. Its first-order contribution to the Taylor
error cancels the linear term of the quadratic cost. -/
noncomputable section
open Real
open scoped RealInnerProductSpace NNReal
namespace Melting.Fine.Scalar

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Nonempty I]

structure Jet (E : Type) where
  val : E → ℝ
  grad : E → E

structure Regular (B t : ℝ) (F : Jet E) : Prop where
  lo : 0 ≤ t
  hi : t ≤ 1
  top : ∀ x, F.val x ≤ B
  size : ∀ x, ‖F.grad x‖ ≤ B
  lip : ∀ x y, (4-t)*‖F.grad x - F.grad y‖ ≤ ‖x-y‖
  taylor : ∀ x y, |F.val x - F.val y - ⟪F.grad y,x-y⟫| ≤ exp (4*t)*‖x-y‖^2

namespace Noise
variable (N : Noise I E) (r : ℝ) (F : Jet E)

def node (x u : E) (i : I) := x + r • N.ξ i + r^2 • N.T u
def score (x u : E) := avg (fun i => F.grad (N.node r x u i))
def bill (x u : E) := avg (fun i => F.val (N.node r x u i)) - r^2/2*⟪u,N.T u⟫

omit [Nonempty I] in
lemma node_sub (x y u v : E) (i : I) :
    N.node r x u i - N.node r y v i = x-y + r^2 • N.T (u-v) := by
  simp only [node,map_sub,smul_sub]; abel

variable {r F} {B t : ℝ}

lemma score_lip (h : Regular B t F) (r : ℝ) (x y u v : E) :
    (4-t)*‖N.score r F x u - N.score r F y v‖ ≤ ‖x-y‖ + r^2*‖u-v‖ := by
  have hp : 0 < 4-t := by linarith [h.hi]
  rw [mul_comm,← le_div_iff₀ hp]
  apply avg_dist
  intro i
  rw [le_div_iff₀ hp,mul_comm]
  apply (h.lip _ _).trans
  rw [node_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  gcongr
  exact N.contraction _

lemma bill_error (h : Regular B t F) (r : ℝ) (x y u v : E) (hv : N.score r F y v = v) :
    |N.bill r F x u - N.bill r F y v - ⟪v,x-y⟫| ≤
      exp (4*t)*‖x-y + r^2 • N.T (u-v)‖^2 + r^2/2*‖u-v‖^2 := by
  let d := x-y + r^2 • N.T (u-v)
  have ht : |avg (fun i => F.val (N.node r x u i) - F.val (N.node r y v i) -
      ⟪F.grad (N.node r y v i),d⟫)| ≤ exp (4*t)*‖d‖^2 := by
    apply abs_avg_le
    intro i
    unfold d; rw [← node_sub N r x y u v i]
    exact h.taylor _ _
  rw [avg_sub,avg_sub,avg_inner,show avg (fun i => F.grad (N.node r y v i)) = v from hv] at ht
  unfold d at ht
  rw [inner_add_right,real_inner_smul_right,abs_le] at ht
  have he := congrArg (fun a => r^2/2*a) (N.expand u v)
  have hu := mul_le_mul_of_nonneg_left (N.variance_bound (u-v)) (by positivity : 0 ≤ r^2/2)
  have hl := mul_nonneg (by positivity : 0 ≤ r^2/2) (N.variance (u-v))
  unfold bill
  rw [abs_le]; constructor <;> linarith only [ht,he,hu,hl]

lemma score_contract (h : Regular B t F) (hr : r^2 ≤ 1) (x : E) :
    ContractingWith (1/2:ℝ≥0) (N.score r F x) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  push_cast
  have hh := N.score_lip h r x x u v
  rw [sub_self,norm_zero,zero_add] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h.hi (norm_nonneg
    (N.score r F x u - N.score r F x v)),mul_le_mul_of_nonneg_right hr (norm_nonneg (u-v)),
    norm_nonneg (N.score r F x u - N.score r F x v)]

variable [CompleteSpace E]

def advance (h : Regular B t F) (hr : r^2 ≤ 1) : Jet E :=
  let b := fun x => ContractingWith.fixedPoint _ (N.score_contract h hr x)
  ⟨fun x => N.bill r F x (b x),b⟩

lemma advance_eq (h : Regular B t F) (hr : r^2 ≤ 1) (x : E) :
    N.score r F x ((N.advance h hr).grad x) = (N.advance h hr).grad x :=
  (N.score_contract h hr x).fixedPoint_isFixedPt

lemma advance_lip (h : Regular B t F) (hr : r^2 ≤ 1) (x y : E) :
    (4-(t+r^2))*‖(N.advance h hr).grad x - (N.advance h hr).grad y‖ ≤ ‖x-y‖ := by
  have hh := N.score_lip h r x y ((N.advance h hr).grad x) ((N.advance h hr).grad y)
  rw [advance_eq,advance_eq] at hh
  linarith only [hh]

lemma price_bound {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (ht : 0 ≤ b) (d : ℝ) :
    exp (4*b) * ((1+a)*d)^2 + a/2*d^2 ≤ exp (4*(b+a))*d^2 := by
  have he : 1 ≤ exp (4*b) := one_le_exp_iff.mpr (by positivity)
  have hh : exp (4*b)*(1+a)^2+a/2 ≤ exp (4*(b+a)) := by
    rw [mul_add,exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (4*a)) (exp_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left (show a^2 ≤ a by nlinarith) (exp_nonneg (4*b)),
      mul_le_mul_of_nonneg_left he ha,ha]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg d)]

lemma advance_regular (h : Regular B t F) (ht : t+r^2 ≤ 1) :
    Regular B (t+r^2) (N.advance h (by linarith [h.lo] : r^2 ≤ 1)) := by
  have hr : r^2 ≤ 1 := by linarith [h.lo]
  let G := N.advance h hr
  refine ⟨add_nonneg h.lo (sq_nonneg _),ht,?_,?_,N.advance_lip h hr,?_⟩
  · intro x
    exact (sub_le_self _ (mul_nonneg (by positivity : 0 ≤ r^2/2) (N.variance (G.grad x)))).trans
      (avg_le fun _ => h.top _)
  · intro x
    rw [← advance_eq]
    exact norm_avg_le fun _ => h.size _
  · intro x y
    have hh : ‖G.grad x-G.grad y‖ ≤ ‖x-y‖ := by
      have he : (4-(t+r^2))*‖G.grad x-G.grad y‖ ≤ ‖x-y‖ := N.advance_lip h hr x y
      exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith : 1 ≤ 4-(t+r^2))) he
    have hn : ‖x-y + r^2 • N.T (G.grad x-G.grad y)‖ ≤ (1+r^2)*‖x-y‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((N.contraction _).trans hh) (sq_nonneg _))
    apply (N.bill_error h r x y (G.grad x) (G.grad y) (N.advance_eq h hr _)).trans
    apply le_trans _ (price_bound (sq_nonneg _) hr h.lo ‖x-y‖)
    gcongr

end Noise
end Melting.Fine.Scalar
