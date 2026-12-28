import Melting.Fine.Scalar.Projection

/-! Square root of the covariance, acting on a copy of the energy space. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace Melting.Fine.Scalar.Frame

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : QuadraticForm ℝ X} (A : Frame P Q E)

abbrev idx (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (Module.finrank ℝ E)

def eig := A.positive.isSymmetric.eigenvectorBasis rfl
def val := A.positive.isSymmetric.eigenvalues rfl

lemma at_eig (i : idx E) : A.T (A.eig i) = A.val i • A.eig i :=
  A.positive.isSymmetric.apply_eigenvectorBasis rfl i

lemma val_nn (i : idx E) : 0 ≤ A.val i := A.positive.nonneg_eigenvalues rfl i

lemma val_le (i : idx E) : A.val i ≤ 1 := by
  have h := A.contraction (A.eig i)
  rwa [at_eig,norm_smul,Real.norm_of_nonneg (A.val_nn i),A.eig.norm_eq_one,mul_one] at h

def root : E →ₗ[ℝ] E where
  toFun x := ∑ i, (√(A.val i)*⟪A.eig i,x⟫) • A.eig i
  map_add' x y := by simp only [inner_add_right,mul_add,add_smul,sum_add_distrib]
  map_smul' c x := by
    simp only [real_inner_smul_right,RingHom.id_apply,smul_sum,smul_smul,mul_left_comm c]

lemma root_symm (x y : E) : ⟪x,A.root y⟫ = ⟪A.root x,y⟫ := by
  simp only [root,LinearMap.coe_mk,AddHom.coe_mk,inner_sum,sum_inner,real_inner_smul_right,
    real_inner_smul_left]
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm x]; ring

lemma root_eig (i : idx E) : A.root (A.eig i) = √(A.val i) • A.eig i := by
  classical
  simp only [root,LinearMap.coe_mk,AddHom.coe_mk]
  rw [sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,A.eig.norm_eq_one,one_pow,mul_one]
  · intro j _ hj
    rw [A.eig.orthonormal.2 hj,mul_zero,zero_smul]
  · simp

lemma root_squared (x : E) : A.root (A.root x) = A.T x := by
  have he : A.root x = ∑ i, (√(A.val i)*⟪A.eig i,x⟫) • A.eig i := rfl
  rw [he,map_sum]
  conv_rhs => rw [← A.eig.sum_repr' x,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,root_eig,smul_smul,map_smul,at_eig,smul_smul,mul_comm (√_),
    mul_assoc,mul_self_sqrt (A.val_nn i)]

lemma root_inner (x y : E) : ⟪A.root x,A.root y⟫ = ⟪x,A.T y⟫ := by
  rw [← root_symm,root_squared]

lemma root_le (x : E) : ‖A.root x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,root_inner]
  exact (A.le_proj _).trans (A.proj_bound _)

lemma root_proj (x : E) : A.proj (A.root x) = A.root x := by
  apply ext_inner_left ℝ
  intro u
  have he : A.root (u-A.proj u) = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← real_inner_self_eq_norm_sq,root_inner]
    obtain ⟨v,hv⟩ := A.image_T (u-A.proj u)
    rw [← hv,inner_sub_left,A.proj_orth,sub_self]
  rw [map_sub,sub_eq_zero] at he
  rw [A.proj_symm,real_inner_comm (A.proj u),A.root_symm,← he,A.root_symm]

end Melting.Fine.Scalar.Frame
