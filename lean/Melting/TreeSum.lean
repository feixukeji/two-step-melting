import Melting.TreeWeight

noncomputable section
open Finset Function Real
namespace Melting.Tree.Polymer

variable {I P X : Type} [LinearOrder I] [Fintype I] [Fintype P] [DecidableEq X]
variable {A : Polymer P X} {ρ : ℝ} (x : X) (r : I) (f : I → I)
set_option linter.unusedSectionVars false

theorem W_bound (h : A.Small univ ρ) {S : Finset I} (hg : Grow f r S) (t : I → ℕ) :
    (Fintype.card P:ℝ)^S.card * (∑ z : I → P, A.W x r f S t z) ≤
    (Fintype.card P:ℝ)^(Fintype.card I) * (ρ/6)^S.card * factor r f S t := by
  classical
  have hr := h.1
  induction hg generalizing t with
  | start =>
    have ht (z : I → P) :
        (∑ l : P, A.W x r f {r} t (update z r l)) ≤ (ρ/6) * (t r).factorial := by
      have hh := mul_le_mul_of_nonneg_left (h.2.2 x)
        (show 0 ≤ ((t r).factorial:ℝ)/6 by positivity)
      apply le_trans _ (hh.trans_eq (by ring))
      rw [atSite,sum_filter,mul_sum]
      apply sum_le_sum
      intro j _
      by_cases he : x ∈ A.sites j
      · simpa [W,node,ok,he] using A.node_bound (t r) j
      · simp [W,node,ok,he]
    rw [card_singleton,pow_one,pow_one,sum_updates r]
    apply (sum_le_sum (s := univ) (fun z _ => ht z)).trans_eq
    simp [factor,degree,Fintype.card_fun,mul_assoc]
  | @step S hg i hi hp ih =>
    rw [card_insert_of_notMem hi,pow_succ,pow_succ,mul_assoc _ _ (∑ _, _),
      sum_updates i,factor_step r f hg hi hp]
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun z _ => leaf_sum x r f h hg hi hp t z))
      (by positivity : 0 ≤ (Fintype.card P:ℝ)^S.card)).trans
    rw [← mul_sum]
    have ht := mul_le_mul_of_nonneg_left (ih (bump t (f i)))
      (show 0 ≤ (ρ/6) * (t i).factorial by positivity)
    linarith only [ht]

theorem fixed_tree (h : A.Small univ ρ) (hg : Grow f r univ) :
    (∑ z : I → P, A.W x r f univ 0 z) ≤ (ρ/6)^(Fintype.card I) * mass univ f := by
  have hn := h.1
  cases isEmpty_or_nonempty P with
  | inl hP =>
    haveI : IsEmpty (I → P) := ⟨fun z => hP.false (z r)⟩
    rw [Fintype.sum_empty]
    apply mul_nonneg (by positivity); exact prod_nonneg fun _ _ => by positivity
  | inr hP =>
    have ht := W_bound x r f h hg 0
    rw [card_univ,mul_assoc] at ht
    apply (le_of_mul_le_mul_left ht (by positivity)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold factor mass
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    simp only [Pi.zero_apply,zero_add]
    exact Nat.cast_le.mpr (Nat.factorial_le (card_le_card
      (filter_subset_filter _ (erase_subset _ _))))

end Melting.Tree.Polymer
