import Melting.Tree
import Mathlib.Data.Nat.Choose.Bounds

/-! A factorial moment for all parent maps. Inserting one child multiplies
the weight by one plus the former number of children at its chosen parent. -/
noncomputable section
open Finset Function
namespace Melting.Tree

variable {I P : Type} [Fintype I] [DecidableEq I]

lemma sum_updates [Fintype P] (i : I) (g : (I → P) → ℝ) :
    (Fintype.card P : ℝ) * ∑ f, g f = ∑ f : I → P, ∑ x, g (update f i x) := by
  let T := fun z : (I → P) × P => (update z.1 i z.2, z.1 i)
  have hT : Involutive T := by
    rintro ⟨f,x⟩; simp [T]
  have h := Equiv.sum_comp hT.toPerm (fun z => g z.1)
  simp only [Fintype.sum_prod_type,Involutive.toPerm,T,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum] at h
  exact h.symm

def degree (S : Finset I) (f : I → I) (i : I) := (S.filter fun j => f j = i).card

lemma degree_sum (S : Finset I) (f : I → I) : ∑ i, degree S f i = S.card := by
  have h : (S : Set I).MapsTo f (univ : Finset I) := fun _ _ => mem_univ _
  simpa [degree] using sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))

lemma degree_insert {S : Finset I} {i : I} (hi : i ∉ S) (f : I → I) (j : I) :
    degree (insert i S) f j = degree S f j + if f i = j then 1 else 0 := by
  by_cases h : f i = j <;> simp [degree,filter_insert,h,hi]

def mass (S : Finset I) (f : I → I) := ∏ i, ((degree S f i).factorial : ℝ)

lemma mass_child {S : Finset I} {i : I} (hi : i ∉ S) (f : I → I) (j : I) :
    mass (insert i S) (update f i j) = (degree S f j + 1 : ℝ) * mass S f := by
  have he (k) : degree S (update f i j) k = degree S f k := by
    unfold degree
    congr 1; exact filter_congr fun l hl => by rw [update_of_ne (show l ≠ i from
      fun he => hi (he ▸ hl))]
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase univ
    (fun k => ((degree S f k).factorial:ℝ)) (mem_univ j)]
  rw [degree_insert hi,he,update_self,ite_eq_left rfl,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,mul_assoc]
  congr 2
  apply prod_congr rfl
  intro k hk
  rw [degree_insert hi,he,update_self,ite_eq_right (Ne.symm (mem_erase.mp hk).1),add_zero]

lemma parent_moment (S : Finset I) [Nonempty I] :
    (Fintype.card I : ℝ)^S.card * ∑ f, mass S f =
      (Fintype.card I : ℝ)^(Fintype.card I) * ((Fintype.card I).ascFactorial S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [mass,degree]
  | @insert i S hi ih =>
    have he (f : I → I) :
        (∑ j, mass (insert i S) (update f i j)) =
          ((S.card : ℝ)+Fintype.card I) * mass S f := by
      simp_rw [mass_child hi]
      rw [← sum_mul,sum_add_distrib,← Nat.cast_sum,degree_sum]
      simp
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc,sum_updates i]
    simp_rw [he]
    rw [← mul_sum,mul_left_comm,ih,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add]
    ring

theorem parent_bound (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (∑ f : I → I, mass univ f) ≤
      (Fintype.card I).factorial * (4:ℝ)^(Fintype.card I) := by
  let n := Fintype.card I
  have h := parent_moment (I := I) univ
  rw [card_univ] at h
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have ht := mul_left_cancel₀ (show (Fintype.card I : ℝ)^n ≠ 0 by positivity) h
  rw [ht,Nat.ascFactorial_eq_factorial_mul_choose',Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (n+n-1).choose n ≤ 4^n := by
    apply (Nat.choose_le_two_pow _ _).trans
    rw [show (4:ℕ)=2^2 by decide,← pow_mul,two_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  exact_mod_cast he

end Melting.Tree
