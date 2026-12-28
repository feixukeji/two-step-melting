import Melting.Fine.Scalar.Root

/-! A spatially independent sign at each output coordinate for each
time step. An arbitrary orthonormal basis is allowed. -/
noncomputable section
open Finset Real
open scoped RealInnerProductSpace Classical
namespace Melting.Fine.Scalar

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Signs (ι : Type) := ι → Bool
def sign (i : ι) (z : Signs ι) : ℝ := if z i then 1 else -1
def negate (ι : Type) : Signs ι ≃ Signs ι where
  toFun z i := !(z i)
  invFun z i := !(z i)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

omit [Fintype ι] [DecidableEq ι] in
lemma sign_neg (i : ι) (z : Signs ι) : sign i (negate ι z) = -sign i z := by
  simp [sign,negate]; split <;> simp_all

lemma sign_pair (i j : ι) :
    avg (fun z => sign i z * sign j z) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    have he (z : Signs ι) : sign i z * sign i z = 1 := by unfold sign; split <;> simp
    simp [he]
  let f := fun z : Signs ι => fun l => if l = i then !(z l) else z l
  have hf : Function.Involutive f := by intro z; ext l; by_cases hl : l = i <;> simp [f,hl]
  have hi (z) : sign i (f z) = -sign i z := by
    rw [← sign_neg]; simp [sign,f,negate]
  have hj (z) : sign j (f z) = sign j z := by simp [sign,f,Ne.symm h]
  have he := avg_equiv (hf.toPerm) (fun z => sign i z * sign j z)
  change avg (fun z => sign i (f z)*sign j (f z)) = _ at he
  simp only [hi,hj,neg_mul,avg,sum_neg_distrib,smul_neg] at he
  rw [ite_eq_right h]
  exact neg_eq_self.mp he

def white (b : OrthonormalBasis ι ℝ E) (z : Signs ι) := ∑ i, sign i z • b i
omit [DecidableEq ι] in
lemma white_neg (b : OrthonormalBasis ι ℝ E) (z : Signs ι) :
    white b (negate ι z) = -white b z := by simp [white,sign_neg]

lemma white_mean (b : OrthonormalBasis ι ℝ E) : avg (white b) = 0 := by
  have he := avg_equiv (negate ι) (white b)
  simp only [white_neg,avg,sum_neg_distrib,smul_neg] at he
  have h : (2:ℝ) • avg (white b) = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero]; exact he
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

lemma white_second (b : OrthonormalBasis ι ℝ E) (x y : E) :
    avg (fun z => ⟪x,white b z⟫ * ⟪y,white b z⟫) = ⟪x,y⟫ := by
  have he (z : Signs ι) : ⟪x,white b z⟫ * ⟪y,white b z⟫ =
      ∑ i, ∑ j, (⟪x,b i⟫ * ⟪b j,y⟫) * (sign i z * sign j z) := by
    simp only [white,inner_sum,real_inner_smul_right,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by rw [real_inner_comm y (b j)]; ring
  simp_rw [he,avg_sum,avg_mul,sign_pair]
  simpa [mul_ite] using b.sum_inner_mul_inner x y

namespace Frame
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ E] {P Q : QuadraticForm ℝ X} (A : Frame P Q E)

def noise (b : OrthonormalBasis ι ℝ E) : Noise (Signs ι) E where
  ξ z := A.root (white b z)
  T := A.T
  contraction := A.contraction
  centered := by rw [← avg_map,white_mean,map_zero]
  second x y := by simp_rw [root_symm,white_second,root_inner]

lemma noise_symm (b : OrthonormalBasis ι ℝ E) : (A.noise b).Symmetric :=
  ⟨negate ι,fun z => by simp [noise,white_neg]⟩

lemma noise_range (b : OrthonormalBasis ι ℝ E) (z : Signs ι) :
    (A.noise b).ξ z ∈ LinearMap.range A.K := by
  change A.root (white b z) ∈ LinearMap.range A.K
  rw [← root_proj]
  exact A.image_proj _

end Frame
end Melting.Fine.Scalar
