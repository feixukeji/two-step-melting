import Melting.Fine.Upper.Gas

noncomputable section
open Orientation Finset Real
open scoped Classical
namespace Melting.Fine.Upper

variable {E : SetE} {p d c a : ℝ} {L : Edge → T → ℝ} {K : SetE → ℝ}
  {I : Finset Flow}

def cost (K : SetE → ℝ) (c : ℝ) (D : Finset SetE) := ∑ A ∈ D, K A ^2 * c^A.card

lemma Gas.iterate (h : Gas E p d c L K I) (ha : 1 ≤ a) (rev : Bool)
    (D : Finset SetE) (hd : D ⊆ parts E) :
    let f := side rev a d
    eval E p L f (order rev D ∅) I ≤ exp (cost K c D) * eval E p L f (order rev ∅ D) I := by
  induction D using Finset.induction_on with
  | empty => simp [cost]
  | @insert A D hA ih =>
    obtain ⟨hm,hs⟩ := insert_subset_iff.mp hd
    have hi := ih hs
    have ht := h.step ha hm hA rev
    cases rev <;> simp only [order,Bool.false_eq_true,↓reduceIte,cost,sum_insert hA,
      exp_add] at hi ht ⊢
    · rw [mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_left hi (exp_nonneg _))
    · rw [mul_comm (exp (K A ^ 2 * c ^ A.card)),mul_assoc]
      exact hi.trans (mul_le_mul_of_nonneg_left ht (exp_nonneg _))

lemma Gas.finite (h : Gas E p d c L K I) (ha : 1 ≤ a) :
    let C := cost K c (parts E)
    (∑ j ∈ I, wt E p j * cap d (phaseSum E L j)) ≤
      exp C * ((∑ j ∈ I, wt E p j) * (2*exp (-d))) ∧
    (∑ j ∈ I, wt E p j) ≤ exp C *
      ∑ j ∈ I, wt E p j * damp a (phaseSum E L j) := by
  have hh (rev) := h.iterate ha rev _ (Subset.refl _)
  have he (f : ℝ → ℝ) : eval E p L f ∅ I = (∑ j ∈ I, wt E p j) * f 0 := by
    simp [eval,val,active,sum_mul]
  have h₁ := hh false
  have h₂ := hh true
  simp only [order,Bool.false_eq_true,↓reduceIte,he,side,damp_zero,mul_one] at h₁ h₂
  simp only [eval,val,active_full h.zero] at h₁ h₂
  refine ⟨h₁.trans ?_,h₂⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cap_zero _)
    (sum_nonneg fun _ _ => wt_nn _ _ _)) (exp_nonneg _)

lemma cost_sum {g : Edge → ℝ} (hg : ∀ e, 0 ≤ g e) (hc : 0 ≤ c) (hu : c ≤ 1/131072)
    (hk : ∀ A ∈ parts E, K A^2 ≤ (A.card : ℝ)^2 * ∑ e ∈ A, g e) :
    cost K c (parts E) ≤ 12*131072*c * ∑ e ∈ E, g e := by
  let z := fun A : SetE => (1/32768:ℝ)^A.card
  have ht (A) (hA : A ∈ parts E) :
      K A^2*c^A.card ≤ 131072*c*z A * ∑ e ∈ A, g e := by
    have hp : 1 ≤ A.card := card_pos.mpr (part_mem.mp hA).2.1
    have he : c^A.card ≤ 131072*c*(1/131072:ℝ)^A.card := by
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show A.card ≠ 0 by omega)
      rw [hn,pow_succ,pow_succ]
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hu n) hc]
    have ha : (A.card:ℝ)^2 ≤ (4:ℝ)^A.card := by
      have h : (A.card:ℝ) ≤ (2:ℝ)^A.card := by exact_mod_cast (Nat.lt_two_pow_self (n := A.card)).le
      apply (pow_le_pow_left₀ (by positivity) h 2).trans_eq
      rw [← pow_mul,mul_comm, pow_mul]; norm_num
    apply (mul_le_mul_of_nonneg_right (hk A hA) (pow_nonneg hc _)).trans
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => hg _)
    apply (mul_le_mul ha he (by positivity) (by positivity)).trans_eq
    unfold z
    rw [mul_left_comm,← mul_pow]; norm_num
  have hb (e) : (∑ A ∈ parts E with e ∈ A, z A) ≤ 12 := by
    have hh := Hot.rooted_sum (D := {e}) (c := 1/32768) (by norm_num) le_rfl
      ((parts E).filter fun A => e ∈ A) (r := 0) (by
        intro A hA
        obtain ⟨hs,he⟩ := mem_filter.mp hA
        exact ⟨(part_mem.mp hs).2.2 e he,by positivity⟩)
    norm_num at hh
    exact hh
  apply le_trans (sum_le_sum ht)
  calc
    _ = ∑ e ∈ E, (131072*c*(∑ A ∈ parts E with e ∈ A, z A)) * g e := by
      simp only [mul_sum,sum_mul]
      simp only [sum_filter]
      rw [sum_comm (s := E)]
      apply sum_congr rfl
      intro A ha
      rw [← sum_filter]
      congr 1
      ext e
      simp only [mem_filter,and_iff_right_of_imp (show e ∈ A → e ∈ E from fun h =>
        (part_mem.mp ha).1 h)]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_left (hb e) hc]) (hg _)

end Melting.Fine.Upper
