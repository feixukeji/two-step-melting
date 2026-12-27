import Melting.Parents
import Melting.Rooting
import Melting.Rooted

noncomputable section
open Finset Function Real
namespace Melting.Tree.Polymer
variable {I P X : Type} [LinearOrder I] [Fintype I] [Fintype P] [DecidableEq X]
variable (A : Polymer P X) (x : X) (r : I) (f : I → I)
set_option linter.unusedSectionVars false

def ok (z : I → P) (i : I) :=
  if i = r then x ∈ A.sites (z i) else ¬ Disjoint (A.sites (z (f i))) (A.sites (z i))
open scoped Classical in
def node (t : I → ℕ) (z : I → P) (i : I) :=
  if A.ok x r f z i then A.budget 4 (z i) * ((A.sites (z i)).card : ℝ)^t i else 0

def W (S : Finset I) (t : I → ℕ) (z : I → P) := ∏ i ∈ S, A.node x r f t z i
def factor (S : Finset I) (t : I → ℕ) :=
  ∏ i ∈ S, ((t i + degree (S.erase r) f i).factorial : ℝ)

lemma W_nonneg (S : Finset I) (t : I → ℕ) (z : I → P) : 0 ≤ A.W x r f S t z := by
  apply prod_nonneg; intro i _
  unfold node; split
  · exact mul_nonneg (A.budget_nonneg _ _) (by positivity)
  · exact le_rfl

lemma node_bound (d : ℕ) (p : P) :
    A.budget 4 p * ((A.sites p).card : ℝ)^d ≤ (d.factorial:ℝ) / 6 * A.budget 8 p := by
  have ht : (1:ℝ) ≤ A.size p := by exact_mod_cast A.pos p
  have hs : ((A.sites p).card : ℝ) ≤ 2*A.size p := by exact_mod_cast A.card p
  have he : 6 ≤ exp (2 * A.size p) := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) 4
    norm_num [sum_range_succ,Nat.factorial] at h
    exact (show (6:ℝ) ≤ exp 2 by linarith).trans (exp_le_exp.mpr (by linarith))
  have hp : ((A.sites p).card : ℝ)^d ≤ exp (2*A.size p) * (d.factorial:ℝ) :=
    (pow_le_pow_left₀ (by positivity) hs d).trans
      ((div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp (2*(A.size p:ℝ)) (by positivity) d))
  apply (mul_le_mul_of_nonneg_left hp (A.budget_nonneg _ _)).trans
  unfold budget
  rw [show 8*(A.size p:ℝ)=4*A.size p+(2*A.size p+2*A.size p) by ring,exp_add,exp_add]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ A.bound p * exp (4*A.size p) *
      exp (2*A.size p) * (d.factorial:ℝ) from by have := A.nonneg p; positivity)
  linarith only [h]

def bump (t : I → ℕ) (i : I) (k : I) := t k + if i=k then 1 else 0

lemma factor_step {S : Finset I} (hg : Grow f r S) {i : I} (hi : i ∉ S) (hp : f i ∈ S)
    (t : I → ℕ) : factor r f (insert i S) t =
      (t i).factorial * factor r f S (bump t (f i)) := by
  have hir : i ≠ r := fun h => hi (h.symm ▸ hg.mem)
  have hfi : f i ≠ i := fun h => hi (h ▸ hp)
  have he : (insert i S).erase r = insert i (S.erase r) := by
    ext k; by_cases h : k = i <;> simp [h,hir]
  have hz : degree (S.erase r) f i = 0 := by
    rw [degree,card_eq_zero,filter_eq_empty_iff]
    intro j hj hh
    apply hi
    rw [← hh]
    exact hg.closed j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  have hi' : i ∉ S.erase r := fun h => hi (mem_erase.mp h).2
  unfold factor
  rw [prod_insert hi,he,degree_insert hi',hz,ite_eq_right hfi,zero_add,add_zero]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [degree_insert hi',bump]
  simp only [Nat.add_assoc,Nat.add_comm (degree _ _ _) _]

variable {A} {ρ : ℝ}

lemma leaf_sum (h : A.Small univ ρ) {S : Finset I} (hg : Grow f r S)
    {i : I} (hi : i ∉ S) (hp : f i ∈ S) (t : I → ℕ) (z : I → P) :
    ∑ l : P, A.W x r f (insert i S) t (update z i l) ≤
      (ρ/6) * (t i).factorial * A.W x r f S (bump t (f i)) z := by
  classical
  have hir : i ≠ r := fun h => hi (h.symm ▸ hg.mem)
  have hfi : f i ≠ i := fun h => hi (h ▸ hp)
  have hold (l) : A.W x r f S t (update z i l) = A.W x r f S t z := by
    apply prod_congr rfl
    intro j hj
    have hn : j ≠ i := fun h => hi (h ▸ hj)
    by_cases hr : j = r
    · simp [node,ok,hr,Ne.symm hir]
    have hf : f j ≠ i := fun he => hi (he ▸ hg.closed _ hj hr)
    simp [node,ok,hr,hn,hf]
  have hinc : A.W x r f S (bump t (f i)) z =
      (A.sites (z (f i))).card * A.W x r f S t z := by
    have ht (j) : A.node x r f (bump t (f i)) z j =
        (if f i = j then ((A.sites (z (f i))).card:ℝ) else 1) * A.node x r f t z j := by
      by_cases he : f i = j
      · subst j; unfold node; split <;> simp [bump,pow_succ]; ring
      · simp [node,bump,he]
    unfold W
    simp_rw [ht]
    rw [prod_mul_distrib,prod_ite_eq_of_mem S (f i) (fun _ => ((A.sites (z (f i))).card:ℝ)) hp]
  have hnew (l) : A.W x r f (insert i S) t (update z i l) =
      A.node x r f t (update z i l) i * A.W x r f S t z := by
    rw [← hold l]; exact prod_insert hi
  simp_rw [hnew,← sum_mul,hinc]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (A.W_nonneg _ _ _ _ _ _)
  have hu := h.sum_touch (z (f i)) (T := A.budget 8) (fun _ => le_rfl)
  apply le_trans _ (show (t i).factorial / (6:ℝ) *
    (∑ j : P, if Disjoint (A.sites (z (f i))) (A.sites j) then 0 else A.budget 8 j) ≤ _
      from (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases he : Disjoint (A.sites (z (f i))) (A.sites j)
  · simp [node,ok,hir,hfi,he]
  · simpa [node,ok,hir,hfi,he] using A.node_bound (t i) j

end Melting.Tree.Polymer
