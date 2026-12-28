import Melting.Fine.Scalar.Windows

noncomputable section
open Orientation Real Finset Melting.Upper.Block
open Melting.Fine.Upper (SetE Connected parts part_mem)
open Melting.Upper (grid_symm square mem_square endpoints)
open scoped Classical RealInnerProductSpace
namespace Melting.Fine.Scalar
variable {n d : ℕ} {x y : ↥(pad n)} {u v X Y : Output n}

def Uniform (B : ℝ) (X : Output n) := ∀ i, |X i| ≤ B

lemma unit_inner (X : Output n) (i : Index n) : ⟪X,unit n i⟫ = X i :=
  EuclideanSpace.inner_basisFun_real _ _ _

namespace Gas
variable {w β r L : ℝ} {A : SetE} (h : Warm w β r L)
def short (n d : ℕ) := (clusters n).filter fun A => A.card < d
def long (n d : ℕ) := (clusters n).filter fun A => ¬ A.card < d
def around (d : ℕ) (i : Index n) := (short n d).filter fun A => i ∈ neighborhood n A

lemma short_budget (n d : ℕ) :
    LocalRule.budget (short n d) (rules h n) (1/4) := by
  simpa using tail_budget h n 0 (short n d) fun _ ha =>
    ⟨(part_mem.mp (mem_filter.mp ha).1).2,Nat.zero_le _⟩
lemma long_budget (n d : ℕ) :
    LocalRule.budget (long n d) (rules h n) (1/4*(1/2)^d) :=
  tail_budget h n d _ fun _ ha =>
    ⟨(part_mem.mp (mem_filter.mp ha).1).2,le_of_not_gt (mem_filter.mp ha).2⟩

lemma around_iff (hx : Deep (reach d) x) (i : Channel) :
    A ∈ around d (x,i) ↔ close x d A := by
  simp only [around,short,clusters,mem_filter,part_mem,neighborhood,mem_univ,true_and]
  constructor
  · exact fun ⟨⟨⟨_,hc⟩,hd⟩,hh⟩ => ⟨hc,hd,hh⟩
  intro ha
  refine ⟨⟨⟨?_,ha.1⟩,ha.2.1⟩,ha.2.2⟩
  intro e he
  exact (edge_mem_iff _ _).mpr (.inl (ha.inside hx (mem_biUnion.mpr
    ⟨e,he,by simp [endpoints]⟩)))

lemma around_tr (hx : Deep (reach d) x) (hy : Deep (reach d) y) (i : Channel) (A : SetE) :
    A ∈ around d (x,i) ↔ tr (y.val-x.val) A ∈ around d (y,i) := by
  rw [around_iff hx,around_iff hy]
  refine ⟨fun ha => ha.tran y,fun ha => ?_⟩
  have ht := ha.tran x
  rw [show x.val-y.val = -(y.val-x.val) by abel,tr_back] at ht
  exact ht

def drift (d : ℕ) (X : Output n) := LocalRule.score (short n d) (rules h n) X
def jac (d : ℕ) (X : Output n) := LocalRule.matrix (short n d) (rules h n) X

lemma drift_eq (d : ℕ) (X : Output n) (i : Index n) :
    drift h d X i = ∑ A ∈ around d i, (rules h n A).d X (unit n i) := by
  rw [← unit_inner,drift,LocalRule.score_test]
  symm
  apply sum_subset (filter_subset _ _)
  intro A ha hn
  have hi : i ∉ neighborhood n A := fun hi => hn (mem_filter.mpr ⟨ha,hi⟩)
  apply abs_nonpos_iff.mp
  apply ((rules h n A).first X (unit n i)).trans
  rw [show (rules h n A).support = neighborhood n A from rfl,loc_unit,ite_eq_right hi,mul_zero]

lemma jac_eq (d : ℕ) (X u : Output n) (i : Index n) :
    jac h d X u i = ∑ A ∈ around d i, (rules h n A).H X (unit n i) u := by
  rw [← unit_inner,jac,LocalRule.matrix_test]
  symm
  apply sum_subset (filter_subset _ _)
  intro A ha hn
  have hi : i ∉ neighborhood n A := fun hi => hn (mem_filter.mpr ⟨ha,hi⟩)
  apply abs_nonpos_iff.mp
  apply ((rules h n A).second X (unit n i) u).trans
  rw [show (rules h n A).support = neighborhood n A from rfl,loc_unit,ite_eq_right hi,
    mul_zero,zero_mul]

lemma drift_local (hx : Deep (reach d) x) (hy : Deep (reach d) y)
    (he : Agree (reach d) x y X Y) (i : Channel) :
    drift h d X (x,i) = drift h d Y (y,i) := by
  rw [drift_eq,drift_eq]
  apply sum_equiv _ (around_tr hx hy i)
  intro A ha
  rw [d_eq,d_eq,slope_translate h hx hy ((around_iff hx i).mp ha) he (agree_unit _ _ _ _)]

lemma jac_local (hx : Deep (reach d) x) (hy : Deep (reach d) y)
    (he : Agree (reach d) x y X Y) (hu : Agree (reach d) x y u v) (i : Channel) :
    jac h d X u (x,i) = jac h d Y v (y,i) := by
  rw [jac_eq,jac_eq]
  apply sum_equiv _ (around_tr hx hy i)
  intro A ha
  rw [H_eq,H_eq]
  congr 2
  exact funext fun t => slope_translate h hx hy ((around_iff hx i).mp ha)
    (he.line hu t) (agree_unit _ _ _ _)

lemma score_uniform {δ : ℝ} {S : Finset SetE} (hs : LocalRule.budget S (rules h n) δ)
    (X : Output n) : Uniform δ (LocalRule.score S (rules h n) X) := by
  intro i
  rw [← unit_inner,LocalRule.score_test]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (hs i)
  apply sum_le_sum
  intro A _
  apply ((rules h n A).first X _).trans
  rw [loc_unit]
  split <;> simp_all

lemma drift_tail (d : ℕ) (X : Output n) :
    Uniform (1/4*(1/2)^d) ((model h n).F.grad X-drift h d X) := by
  have he : (model h n).F.grad X = drift h d X + LocalRule.score (long n d) (rules h n) X := by
    apply ext_inner_right ℝ
    intro v
    change ⟪LocalRule.score (clusters n) (rules h n) X,v⟫ = _
    rw [drift,inner_add_left,LocalRule.score_test,LocalRule.score_test,LocalRule.score_test]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  rw [he,add_sub_cancel_left]
  exact score_uniform h (long_budget h n d) _

lemma jac_tail (d : ℕ) (X u : Output n) :
    ‖(model h n).U X u - jac h d X u‖ ≤ 1/4*(1/2)^d*‖u‖ := by
  have he : (model h n).U X u = jac h d X u + LocalRule.matrix (long n d) (rules h n) X u := by
    apply ext_inner_right ℝ
    intro v
    change ⟪LocalRule.matrix (clusters n) (rules h n) X u,v⟫ = _
    rw [jac,inner_add_left,LocalRule.matrix_test,LocalRule.matrix_test,LocalRule.matrix_test]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  rw [he,add_sub_cancel_left]
  exact (long_budget h n d).op (by positivity) X u

end Gas
end Melting.Fine.Scalar
