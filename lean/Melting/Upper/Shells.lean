import Melting.Upper.Profile

noncomputable section
open Orientation Finset Real
namespace Melting.Upper

lemma sum_decay (m n : ℕ) :
    ∑ x ∈ square 0 n, decay m x ^ 2 ≤
      1+8*(∑ j ∈ range n, ((j:ℝ)+1)⁻¹) := by
  induction n with
  | zero =>
    have he : square 0 0 = {0} := by
      ext x
      simp [square,Block.squareAt,Prod.ext_iff]
    rw [he,sum_singleton,range_zero,sum_empty,mul_zero,add_zero]
    apply pow_le_one₀ (decay_pos _ _).le
    exact (div_le_one (radial_pos _ _)).mpr (radial_one _ _)
  | succ n ih =>
    let D := square 0 (n+1) \ square 0 n
    have hc : D.card = 8*(n+1) := by
      rw [show D = _ from rfl,card_sdiff_of_subset (square_mono _ (Nat.le_succ _)),card_square,card_square]
      exact Nat.sub_eq_of_eq_add (by simp only [Nat.succ_eq_add_one]; ring)
    have ht (x) (hx : x ∈ D) : decay m x ^ 2 ≤ (1/((n:ℝ)+1))^2 := by
      have he : grid 0 x = n+1 := by
        simp only [D,mem_sdiff,mem_square] at hx; omega
      apply pow_le_pow_left₀ (decay_pos _ _).le
      apply one_div_le_one_div_of_le (by positivity)
      unfold radial
      rw [he]; push_cast
      linarith [le_max_right (√(m:ℝ)) (1+((n:ℝ)+1))]
    have he : ∑ x ∈ D, decay m x ^ 2 ≤ 8*((n:ℝ)+1)⁻¹ := by
      apply (sum_le_card_nsmul _ _ _ ht).trans
      rw [hc,nsmul_eq_mul]; push_cast
      exact le_of_eq (by field_simp)
    rw [← sum_sdiff (square_mono 0 (Nat.le_succ n)),sum_range_succ]
    unfold D at he
    linarith

lemma decay_sum_log {m : ℕ} (h : Large m) :
    ∑ x ∈ square 0 (m+1), decay m x^2 ≤ 18*(1+log m) := by
  have hm : (1:ℝ) ≤ m := by linarith [h.1]
  have hp : (0:ℝ) < m := by linarith
  have hl : (∑ i ∈ range (m+1), ((i:ℝ)+1)⁻¹) ≤ 1+log (↑(m+1):ℝ) := by
    simpa [harmonic] using harmonic_le_one_add_log (m+1)
  have he := log_le_log (by positivity : 0 < ((m+1:ℕ):ℝ))
    (show ((m+1:ℕ):ℝ) ≤ 2*m by push_cast; linarith)
  rw [log_mul (by norm_num) hp.ne'] at he
  linarith only [hl,he,sum_decay m (m+1),log_nonneg hm,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma count_near {I : Type} [Fintype I] (n : ℕ) (D : Finset T) (p : I → T)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ x ∈ D, ∑ i : I, if grid x (p i) ≤ n then f i else 0) ≤
      ((2:ℝ)*n+1)^2 * ∑ i, f i := by
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  have hs : D.filter (fun x => grid x (p i) ≤ n) ⊆ square (p i) n :=
    fun x hx => mem_square.mpr (by rw [grid_symm]; exact (mem_filter.mp hx).2)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf i)
  exact_mod_cast (card_le_card hs).trans_eq (card_square _ _)

lemma count_tails (m : ℕ) (f : T → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ e ∈ edges (hex m), f (tail e)) ≤ 3 * ∑ x ∈ square 0 (m+1), f x := by
  let p := fun e : Edge => (tail e,e.2)
  have hi : Function.Injective p := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    obtain ⟨he,rfl⟩ := Prod.mk.inj h
    fin_cases i <;> simp [tail] at he <;> simp [he]
  apply le_trans (b := ∑ z ∈ square 0 (m+1) ×ˢ (univ : Finset (Fin 3)), f z.1)
  · apply sum_le_sum_of_injOn p hi.injOn
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨(support_square m i hi).1,mem_univ _⟩
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => hf _
  simp [sum_product,mul_sum]

end Melting.Upper
