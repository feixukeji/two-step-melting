import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite uniform noise and covariance contractions, in real Hilbert
space coordinates. -/
noncomputable section
open Finset
open scoped RealInnerProductSpace NNReal
namespace Melting.Fine.Scalar

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def avg (f : I → E) := (Fintype.card I : ℝ)⁻¹ • ∑ i, f i

lemma avg_add (f g : I → E) : avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg,sum_add_distrib,smul_add]; rfl
lemma avg_sub (f g : I → E) : avg (fun i => f i - g i) = avg f - avg g := by
  rw [avg,sum_sub_distrib,smul_sub]; rfl
lemma avg_smul (a : ℝ) (f : I → E) : avg (fun i => a • f i) = a • avg f := by
  rw [avg,← smul_sum,smul_comm]; rfl
lemma avg_mul (a : ℝ) (f : I → ℝ) : avg (fun i => a * f i) = a * avg f :=
  avg_smul a _
lemma avg_inner (f : I → E) (u : E) : avg (fun i => ⟪f i,u⟫) = ⟪avg f,u⟫ := by
  rw [avg,avg,real_inner_smul_left,sum_inner,smul_eq_mul]
lemma inner_avg (f : I → E) (u : E) : avg (fun i => ⟪u,f i⟫) = ⟪u,avg f⟫ := by
  rw [avg,avg,real_inner_smul_right,inner_sum,smul_eq_mul]
lemma avg_norm_le (f : I → E) : ‖avg f‖ ≤ avg (fun i => ‖f i‖) := by
  rw [avg,avg,norm_smul,Real.norm_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
lemma avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  rw [avg,avg,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

variable [Nonempty I]
@[simp] lemma avg_const (x : E) : avg (fun _ : I => x) = x := by
  rw [avg,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

lemma avg_le {f : I → ℝ} {b : ℝ} (h : ∀ i, f i ≤ b) : avg f ≤ b :=
  (avg_mono h).trans_eq (avg_const b)

lemma norm_avg_le {f : I → E} {b : ℝ} (h : ∀ i, ‖f i‖ ≤ b) : ‖avg f‖ ≤ b :=
  (avg_norm_le _).trans (avg_le h)

lemma abs_avg_le {f : I → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) : |avg f| ≤ b := by
  simp only [← Real.norm_eq_abs] at h ⊢
  exact norm_avg_le h

lemma avg_dist {f g : I → E} {b : ℝ} (h : ∀ i, ‖f i-g i‖ ≤ b) :
    ‖avg f - avg g‖ ≤ b := by rw [← avg_sub]; exact norm_avg_le h

structure Noise (I E : Type) [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  ξ : I → E
  T : E →ₗ[ℝ] E
  centered : avg ξ = 0
  second : ∀ x y, avg (fun i => ⟪x,ξ i⟫ * ⟪y,ξ i⟫) = ⟪x,T y⟫
  contraction : ∀ y, ‖T y‖ ≤ ‖y‖

namespace Noise
variable (N : Noise I E)
omit [Nonempty I] in
lemma symm (x y : E) : ⟪x,N.T y⟫ = ⟪y,N.T x⟫ := by
  rw [← N.second,← N.second]; congr 1; funext i; ring

lemma variance (x : E) : 0 ≤ ⟪x,N.T x⟫ := by
  rw [← N.second,← avg_const (I := I) (0:ℝ)]
  exact avg_mono fun _ => mul_self_nonneg _

omit [Nonempty I] in
lemma bilinear (x y : E) : |⟪x,N.T y⟫| ≤ ‖x‖*‖y‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (N.contraction _) (norm_nonneg _))

omit [Nonempty I] in
lemma variance_bound (x : E) : ⟪x,N.T x⟫ ≤ ‖x‖^2 :=
  (le_abs_self _).trans ((N.bilinear x x).trans_eq (sq _).symm)

omit [Nonempty I] in
lemma expand (x y : E) :
    ⟪x,N.T x⟫ - ⟪y,N.T y⟫ =
      2*⟪y,N.T (x-y)⟫ + ⟪x-y,N.T (x-y)⟫ := by
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,N.symm x y]; ring

end Noise
end Melting.Fine.Scalar
