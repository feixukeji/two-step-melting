import Melting.Fine.Scalar.Mean
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Prefix projections on finite histories. A time step refreshes all
spatial noise at once, so the averaged projection commutes with every
deterministic operator on the spatial coordinates. -/
noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace Melting.Fine.Scalar

variable {I J E E' : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {n : ℕ}

lemma avg_equiv (e : I ≃ J) (f : J → E) : avg (fun i => f (e i)) = avg f := by
  rw [avg,avg,Fintype.card_congr e,e.sum_comp]

lemma avg_prod (f : I × J → E) : avg f = avg fun i => avg fun j => f (i,j) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,mul_inv,
    Fintype.sum_prod_type,← smul_sum,mul_smul]

lemma avg_map (L : E →ₗ[ℝ] E') (f : I → E) : L (avg f) = avg (fun i => L (f i)) := by
  simp [avg,map_sum]

lemma avg_sum {α : Type} (s : Finset α) (f : α → I → E) :
    avg (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, avg (f a) := by
  simp only [avg,smul_sum]
  rw [sum_comm]

lemma avg_sq_le [Nonempty I] (f : I → E) :
    ‖avg f‖^2 ≤ avg fun i => ‖f i‖^2 := by
  have h (i) : 2*⟪avg f,f i⟫ ≤ ‖avg f‖^2 + ‖f i‖^2 := by
    have ht := sq_nonneg ‖avg f-f i‖
    rw [norm_sub_sq_real] at ht; linarith
  have hh := avg_mono h
  rw [avg_mul,inner_avg,real_inner_self_eq_norm_sq,avg_add,avg_const] at hh
  linarith

abbrev History (n : ℕ) (I : Type) := Fin n → I

def push (i : I) (x : History n I) : History (n+1) I := Fin.cons i x

lemma avg_push (f : History (n+1) I → E) :
    avg f = avg fun i => avg fun x : History n I => f (push i x) := by
  rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (n+1) => I)) f,avg_prod]; rfl

def join (j : Fin n) (x y : History n I) : History n I := fun i => if i < j then x i else y i
def past (j : Fin n) (f : History n I → E) (x : History n I) := avg fun y => f (join j x y)
def predict (f : History n I → E) (x : History n I) := avg fun j => past j f x

omit [Fintype I] in
lemma join_push (j : Fin n) (i l : I) (x y : History n I) :
    join j.succ (push i x) (push l y) = push i (join j x y) := by
  funext k
  cases k using Fin.cases <;> simp [join,push]

lemma past_zero (f : History (n+1) I → E) (x) : past 0 f x = avg f := by
  have he (y : History (n+1) I) : join 0 x y = y := by funext i; simp [join]
  simp [past,he]

lemma past_push [Nonempty I] (j : Fin n) (f : History (n+1) I → E) (i : I) (x : History n I) :
    past j.succ f (push i x) = past j (fun y => f (push i y)) x := by
  rw [past,avg_push]
  simp only [join_push,avg_const,past]

lemma avg_comm (f : I → J → E) :
    avg (fun i => avg (f i)) = avg fun j => avg (fun i => f i j) := by
  rw [← avg_prod (fun p : I × J => f p.1 p.2),
    ← avg_prod (fun p : J × I => f p.2 p.1),← avg_equiv (Equiv.prodComm I J)
      (fun p : J × I => f p.2 p.1)]
  rfl

def swap (j : Fin n) : History n I × History n I ≃ History n I × History n I where
  toFun p := (join j p.1 p.2,join j p.2 p.1)
  invFun p := (join j p.1 p.2,join j p.2 p.1)
  left_inv p := by ext i <;> by_cases hi : i < j <;> simp [join,hi]
  right_inv p := by ext i <;> by_cases hi : i < j <;> simp [join,hi]

variable [Nonempty I]
lemma avg_past (j : Fin n) (f : History n I → E) : avg (past j f) = avg f := by
  have h := avg_equiv (swap (I := I) j) (fun p => f p.1)
  rw [avg_prod,avg_prod (fun p : History n I × History n I => f p.1)] at h
  unfold past
  simpa only [avg_const,swap,Equiv.coe_fn_mk] using h

lemma past_l2 (j : Fin n) (f : History n I → E) :
    avg (fun x => ‖past j f x‖^2) ≤ avg fun x => ‖f x‖^2 := by
  rw [← avg_past j (fun x => ‖f x‖^2)]
  exact avg_mono fun x => avg_sq_le (fun y => f (join j x y))

lemma predict_l2 [NeZero n] (f : History n I → E) :
    avg (fun x => ‖predict f x‖^2) ≤ avg fun x => ‖f x‖^2 := by
  apply le_trans (avg_mono fun x => avg_sq_le (fun j => past j f x))
  rw [avg_comm]
  exact avg_le fun j => past_l2 j f

lemma avg_predict [NeZero n] (f : History n I → E) : avg (predict f) = avg f := by
  unfold predict
  rw [avg_comm]
  simp only [avg_past,avg_const]

omit [Nonempty I] in
lemma predict_sub (f g : History n I → E) :
    predict (fun x => f x - g x) = fun x => predict f x - predict g x := by
  funext x; simp only [predict,past,avg_sub]

omit [Nonempty I] in
lemma predict_map (L : E →ₗ[ℝ] E') (f : History n I → E) (x) :
    L (predict f x) = predict (fun i => L (f i)) x := by simp only [predict,past,avg_map]

end Melting.Fine.Scalar
