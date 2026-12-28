import Melting.Fine.Scalar.Local

/-! Summing local derivatives. The Lipschitz constant of the drift
and the operator norm of the linearization use a single row budget. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace Classical
namespace Melting.Fine.Scalar
variable {ι J : Type} [Fintype ι]

def vector (f : Vec ι →ₗ[ℝ] ℝ) : Vec ι :=
  WithLp.toLp 2 (fun i => f (EuclideanSpace.basisFun ι ℝ i))

lemma vector_test (f : Vec ι →ₗ[ℝ] ℝ) (v : Vec ι) : ⟪vector f,v⟫ = f v := by
  have hh := congrArg f ((EuclideanSpace.basisFun ι ℝ).sum_repr v)
  simpa [vector,PiLp.inner_apply,map_sum] using hh

lemma norm_bound {x : Vec ι} {C : ℝ} (hc : 0 ≤ C) (h : ∀ v, |⟪x,v⟫| ≤ C*‖v‖) : ‖x‖ ≤ C := by
  rcases eq_or_ne x 0 with rfl|hn
  · simpa
  have hh := h x
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hn)

namespace LocalRule
variable (s : Finset J) (F : J → LocalRule ι)

def score (x : Vec ι) := vector (∑ j ∈ s, (F j).d x)
def matrix (x : Vec ι) : Vec ι →ₗ[ℝ] Vec ι where
  toFun u := vector (∑ j ∈ s, ((F j).H x).flip u)
  map_add' u v := by ext; simp [vector,sum_add_distrib]
  map_smul' c u := by ext; simp [vector,mul_sum]

def jet : Jet (Vec ι) := ⟨fun x => ∑ j ∈ s, (F j).val x,score s F⟩

lemma score_test (x v : Vec ι) : ⟪score s F x,v⟫ = ∑ j ∈ s, (F j).d x v := by
  rw [score,vector_test,LinearMap.sum_apply]

lemma matrix_test (x v u : Vec ι) : ⟪matrix s F x u,v⟫ = ∑ j ∈ s, (F j).H x v u := by
  simp only [matrix,LinearMap.coe_mk,AddHom.coe_mk,vector_test,LinearMap.sum_apply,LinearMap.flip_apply]

def budget (δ : ℝ) :=
  ∀ i, ∑ j ∈ s, (if i ∈ (F j).support then (F j).weight else 0) ≤ δ

variable {s F} {δ : ℝ}

lemma budget.diagonal (h : budget s F δ) (x : Vec ι) :
    (∑ j ∈ s, (F j).weight * loc (F j).support x ^ 2) ≤ δ * ‖x‖^2 := by
  have he (j) : (F j).weight * loc (F j).support x ^ 2 =
      ∑ i, (if i ∈ (F j).support then (F j).weight else 0) * (x i)^2 := by
    rw [loc_sq,mul_sum]
    simp [ite_mul]
  simp_rw [he]
  rw [sum_comm,EuclideanSpace.real_norm_sq_eq,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

lemma budget.bilinear (hd : 0 ≤ δ) (h : budget s F δ) (x y : Vec ι) :
    (∑ j ∈ s, (F j).weight * loc (F j).support x * loc (F j).support y) ≤ δ*‖x‖*‖y‖ := by
  let f := fun z j => (F j).weight * loc (F j).support z ^ 2
  have hp (z j) : 0 ≤ f z j := mul_nonneg (F j).nn (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  apply (sum_sq_le_sum_mul_sum_of_sq_le_mul s (f := f x) (g := f y) (fun _ _ => hp _ _)
    (fun _ _ => hp _ _) (fun _ _ => by unfold f; exact le_of_eq (by ring))).trans
  exact (mul_le_mul (h.diagonal x) (h.diagonal y) (sum_nonneg fun _ _ => hp _ _)
    (by positivity)).trans_eq (by ring)

lemma budget.lip (hd : 0 ≤ δ) (h : budget s F δ) (x y : Vec ι) :
    ‖score s F x-score s F y‖ ≤ δ*‖x-y‖ := by
  apply norm_bound (by positivity)
  intro v
  rw [inner_sub_left,score_test,score_test,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum fun j _ => (F j).lip x y v).trans
    ((h.bilinear hd v (x-y)).trans_eq (mul_right_comm _ _ _))

lemma budget.op (hd : 0 ≤ δ) (h : budget s F δ) (x u : Vec ι) :
    ‖matrix s F x u‖ ≤ δ*‖u‖ := by
  apply norm_bound (by positivity)
  intro v
  rw [matrix_test]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum fun j _ => (F j).second x v u).trans
    ((h.bilinear hd v u).trans_eq (mul_right_comm _ _ _))

lemma total_nn (s : Finset J) (F : J → LocalRule ι) : 0 ≤ ∑ i ∈ s, (F i).weight :=
  sum_nonneg fun _ _ => (F _).nn

lemma regular (h : budget s F (1/4)) : Regular (∑ j ∈ s, (F j).weight) 0 (jet s F) := by
  refine ⟨le_rfl,zero_le_one,fun x => sum_le_sum fun j _ =>
    le_trans (le_abs_self _) ((F j).top x),?_,?_,?_⟩
  · intro x
    apply norm_bound (total_nn s F)
    intro v
    change |⟪score s F x,v⟫| ≤ _
    rw [score_test,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun j _ => ((F j).first x v).trans
      (mul_le_mul_of_nonneg_left (loc_le _ _) (F j).nn)
  · intro x y
    change (4-0)*‖score s F x-score s F y‖ ≤ _
    linarith only [h.lip (by norm_num) x y]
  · intro x y
    simp only [jet,score_test,← sum_sub_distrib,mul_zero,exp_zero,one_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun j _ => (F j).taylor x y).trans
    exact (h.diagonal _).trans (mul_le_of_le_one_left (sq_nonneg _) (by norm_num))

lemma hessian (h : budget s F (1/4)) : Hessian (jet s F) (matrix s F) (1/4) := by
  refine ⟨by norm_num,fun x v => by linarith only [h.op (by norm_num) x v],?_⟩
  intro x y
  apply norm_bound (by positivity)
  intro v
  simp only [jet,inner_sub_left,score_test,matrix_test,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.diagonal (x-y)) (norm_nonneg v))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  apply ((F i).taylor₂ x y v).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (loc_le _ _) (mul_nonneg (F i).nn (sq_nonneg _))

end LocalRule
end Melting.Fine.Scalar
