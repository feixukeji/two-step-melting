import Orientation.Joint.Phase

/-! Each root is used once. At each dyadic diameter, count all roots
whose coordinate box can contain the chosen edge. -/
noncomputable section
open Real Finset
namespace Orientation.Joint
variable {α : Type} [Fintype α]

def decay (j : ℕ) : ℝ := (1/2:ℝ)^j / ((2:ℝ)^j)^2

lemma decay_pos (j : ℕ) : 0 < decay j := by unfold decay; positivity
lemma decay_le (j : ℕ) : decay j ≤ 1 := by
  rw [decay,div_le_iff₀ (by positivity),one_mul]
  exact (pow_le_one₀ (by norm_num) (by norm_num)).trans
    (one_le_pow₀ (one_le_pow₀ (by norm_num)))

lemma count_roots (o : α → Face) (ho : Function.Injective o) (J : α → ℕ)
    (e : Edge) (j : ℕ) :
    (({i | e.1 ∈ box (o i).1 (2^J i) ∧ J i = j} : Finset α).card : ℝ) ≤
      50 * ((2:ℝ)^j)^2 := by
  let S : Finset α := {i | e.1 ∈ box (o i).1 (2^J i) ∧ J i = j}
  let U := box e.1 (2^j) ×ˢ (univ : Finset Bool)
  have hc : S.card ≤ U.card := by
    rw [← card_image_of_injective S ho]
    apply card_le_card
    rw [image_subset_iff]
    intro i hi
    obtain ⟨_,he,hj⟩ := mem_filter.mp hi
    rw [hj] at he
    simp [U,box] at he ⊢
    omega
  have hu : U.card = (4*2^j+1)^2 * 2 := by simp [U,box_card]
  rw [hu] at hc
  apply le_trans (Nat.cast_le.mpr hc)
  push_cast
  have hp : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  nlinarith [sq_nonneg ((2:ℝ)^j-1)]

theorem root_multiplicity (o : α → Face) (ho : Function.Injective o) (J : α → ℕ)
    (e : Edge) :
    ∑ i ∈ univ.filter (fun i => e.1 ∈ box (o i).1 (2^J i)), decay (J i) ≤ 100 := by
  let S := univ.filter (fun i => e.1 ∈ box (o i).1 (2^J i))
  have hm : (S : Set α).MapsTo J (S.image J) := fun i hi => mem_image_of_mem J hi
  change ∑ i ∈ S, decay (J i) ≤ _
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ j ∈ S.image J, 50 * (1/2:ℝ)^j := by
      apply sum_le_sum
      intro j _
      rw [sum_congr (s₂ := {i ∈ S | J i = j}) (g := fun _ => decay j) rfl (by
        intro i hi; rw [(mem_filter.mp hi).2]),sum_const,nsmul_eq_mul]
      have hc : (({i ∈ S | J i = j}).card : ℝ) ≤ 50 * ((2:ℝ)^j)^2 := by
        simpa only [S,filter_filter] using count_roots o ho J e j
      apply (mul_le_mul_of_nonneg_right hc (decay_pos j).le).trans_eq
      unfold decay
      field_simp
    _ ≤ 100 := by
      rw [← mul_sum]
      have hh : ∑ j ∈ S.image J, (1/2:ℝ)^j ≤ 2 :=
        (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
          tsum_geometric_two
      linarith

def nearby (o : Face) (j : ℕ) := box o.1 (2^j) ×ˢ (univ : Finset (Fin 3))

theorem weighted_boxes (o : α → Face) (ho : Function.Injective o) (J : α → ℕ)
    (c : Edge → ℝ) (hc : ∀ e, 0 ≤ c e) {H : ℝ} (hH : ∀ S : Finset Edge, ∑ e ∈ S, c e ≤ H) :
    ∑ i, decay (J i) * (∑ e ∈ nearby (o i) (J i), c e) ≤ 100 * H := by
  let S := univ.biUnion (fun i => nearby (o i) (J i))
  have he (i : α) : ∑ e ∈ nearby (o i) (J i), c e =
      ∑ e ∈ S, if e.1 ∈ box (o i).1 (2^J i) then c e else 0 := by
    rw [← sum_filter]
    apply sum_congr _ (by intros; rfl)
    ext e
    have hu : e.1 ∈ box (o i).1 (2^J i) → e ∈ S :=
      fun h => mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr ⟨h,mem_univ _⟩⟩
    simpa [nearby] using hu
  simp_rw [he,mul_sum]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hH S) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
  exact mul_le_mul_of_nonneg_right (root_multiplicity o ho J e) (hc e)

end Orientation.Joint
