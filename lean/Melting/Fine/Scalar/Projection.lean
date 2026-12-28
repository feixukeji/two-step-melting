import Melting.Fine.Scalar.Unpin
import Melting.Fine.Scalar.Response
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Energy coordinates. The inverse precision becomes the orthogonal
projection; subtracting the independent-bond covariance gives the
positive contraction used in the noise recursion. -/
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace Melting.Fine.Scalar

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P Q : QuadraticForm ℝ X}

structure Frame (P Q : QuadraticForm ℝ X) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  K : X →ₗ[ℝ] E
  pos : P.PosDef
  pos' : Q.PosDef
  le : ∀ x, P x ≤ Q x
  norm : ∀ x, ‖K x‖^2 = 2*P x

namespace Frame
variable (A : Frame P Q E)

def pull : E →ₗ[ℝ] (X →ₗ[ℝ] ℝ) where
  toFun u := (innerₗ E u).comp A.K
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
omit [FiniteDimensional ℝ X] in
lemma pull_apply (u : E) (x : X) : A.pull u x = ⟪u,A.K x⟫ := rfl

def proj := A.K.comp ((inverse A.pos).toLinearMap.comp A.pull)
def localCov := A.K.comp ((inverse A.pos').toLinearMap.comp A.pull)
def T := A.proj - A.localCov

lemma proj_eq (x : E) : A.proj x = A.K (inverse A.pos (A.pull x)) := rfl
lemma local_eq (x : E) : A.localCov x = A.K (inverse A.pos' (A.pull x)) := rfl
lemma image_proj (x : E) : A.proj x ∈ LinearMap.range A.K := ⟨_,A.proj_eq x |>.symm⟩
lemma image_T (x : E) : A.T x ∈ LinearMap.range A.K :=
  (LinearMap.range A.K).sub_mem (A.image_proj x) ⟨_,(A.local_eq x).symm⟩

omit [FiniteDimensional ℝ X] in
lemma polar (x y : X) : P.polarBilin x y = ⟪A.K x,A.K y⟫ := by
  rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar]
  have h := A.norm (x+y)
  rw [map_add,norm_add_sq_real] at h
  linarith only [h,A.norm x,A.norm y]

omit [FiniteDimensional ℝ X] in
lemma pull_K (x : X) : A.pull (A.K x) = P.polarBilin x :=
  LinearMap.ext fun y => (A.polar x y).symm

lemma proj_K (x : X) : A.proj (A.K x) = A.K x := by
  rw [proj_eq,pull_K]
  exact congrArg A.K (inverse_unique A.pos _ x fun _ => rfl)

lemma proj_symm (x y : E) : ⟪x,A.proj y⟫ = ⟪y,A.proj x⟫ :=
  inverse_symm A.pos (A.pull y) (A.pull x)
lemma local_symm (x y : E) : ⟪x,A.localCov y⟫ = ⟪y,A.localCov x⟫ :=
  inverse_symm A.pos' (A.pull y) (A.pull x)
lemma symm (x y : E) : ⟪x,A.T y⟫ = ⟪y,A.T x⟫ := by
  rw [T,LinearMap.sub_apply,LinearMap.sub_apply,inner_sub_right,inner_sub_right,
    proj_symm,local_symm]
lemma proj_orth (x : E) (y : X) : ⟪A.proj x,A.K y⟫ = ⟪x,A.K y⟫ := by
  rw [real_inner_comm,A.proj_symm,A.proj_K]

lemma proj_self (x : E) : ⟪x,A.proj x⟫ = ‖A.proj x‖^2 := by
  obtain ⟨y,hy⟩ := A.image_proj x
  calc
    _ = ⟪A.proj x,A.proj x⟫ := by conv_lhs => rw [← hy,← A.proj_orth x y,hy]
    _ = _ := real_inner_self_eq_norm_sq _

lemma proj_bound (x : E) : ⟪x,A.proj x⟫ ≤ ‖x‖^2 := by
  have h := sq_nonneg ‖x-A.proj x‖
  rw [norm_sub_sq_real] at h
  linarith only [h,A.proj_self x]

lemma T_eq (x : E) : ⟪x,A.T x⟫ = variance A.pos (A.pull x) - variance A.pos' (A.pull x) := by
  rw [T,LinearMap.sub_apply,inner_sub_right]; rfl
lemma nn (x : E) : 0 ≤ ⟪x,A.T x⟫ := by
  rw [T_eq]; exact sub_nonneg.mpr (variance_mono _ _ A.le _)
lemma le_proj (x : E) : ⟪x,A.T x⟫ ≤ ⟪x,A.proj x⟫ := by
  rw [T_eq]; exact sub_le_self _ (variance_nn _ _)

lemma positive : A.T.IsPositive := by
  rw [LinearMap.isPositive_iff]
  constructor
  · intro x y
    rw [real_inner_comm]
    exact A.symm y x
  · intro x; rw [real_inner_comm]; exact A.nn x

lemma contraction (x : E) : ‖A.T x‖ ≤ ‖x‖ := by
  have h := A.nn (x - A.T x)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,A.symm x (A.T x),
    real_inner_self_eq_norm_sq] at h
  have h₁ := (A.le_proj x).trans (A.proj_bound x)
  have h₂ := (A.le_proj (A.T x)).trans (A.proj_bound _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

def repr (F : X →ₗ[ℝ] ℝ) := A.K (inverse A.pos F)
lemma repr_eq (F : X →ₗ[ℝ] ℝ) (x : X) : ⟪A.repr F,A.K x⟫ = F x := by
  rw [repr,← A.polar,inverse_eq]

lemma damp_eq (F : X →ₗ[ℝ] ℝ) (z : E) (hz : ∀ x, ⟪z,A.K x⟫ = F x) :
    damping A.pos A.pos' F = exp (-⟪z,A.T z⟫/2) := by
  have h : A.pull z = F := LinearMap.ext hz
  rw [A.T_eq,h,damping]

end Frame
end Melting.Fine.Scalar
