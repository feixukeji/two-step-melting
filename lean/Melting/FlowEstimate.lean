import Melting.FlowSum
import Melting.HotTail

noncomputable section
open Orientation Finset Real
namespace Melting.Hot
open scoped Classical

variable {J : Type} [Zero J] [DecidableEq J] {Λ : Region}
  {x y : T} {δ : ℝ} {k : V} {a : ℝ}

lemma rooted_sum {D : Finset Edge} {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1/32768)
    (I : Finset (Finset Edge)) {r : ℝ} (hi : ∀ S ∈ I, Rooted neighbors D S ∧ r ≤ S.card) :
    (∑ B ∈ I, c^B.card) ≤ 2^D.card * (6 * exp (-(log 2) * r)) := by
  let S := I.image Finset.card
  have hs : (I : Set (Finset Edge)).MapsTo Finset.card S :=
    fun _ he => mem_image_of_mem _ he
  have hr (n) (hn : n ∈ S) : r ≤ (n:ℝ) := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hn
    exact (hi B hB).2
  rw [← sum_fiberwise_of_maps_to hs]
  apply le_trans _ (mul_le_mul_of_nonneg_left (support_tail (c := 4096*c/36)
    (by positivity) (by linarith) S r hr) (by positivity))
  unfold sumTo
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  let R := I.filter (fun B => B.card = n)
  have he : (∑ B ∈ R, c^B.card) = R.card * c^n := by
    rw [sum_congr rfl (g := fun _ => c^n) (fun B hB => by rw [(mem_filter.mp hB).2]),
      sum_const,nsmul_eq_mul]
  rw [he]
  have ht : (R.card : ℝ) ≤ 2^D.card * 4096^n := by
    exact_mod_cast count_with_marks D n R (fun B hB =>
      ⟨(mem_filter.mp hB).2,(hi B (mem_filter.mp hB).1).1⟩)
  apply (mul_le_mul_of_nonneg_right ht (pow_nonneg hc n)).trans
  rw [mul_assoc,← mul_pow,mul_assoc (3 * _),← mul_pow,show 36*(4096*c/36) = 4096*c by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem Current.partial_bound (A : Current J Λ) {c K Z : ℝ} (hs : A.Small c K)
    (hc : c ≤ 1/32768) (hz : A.Denom Z) (hd : Valid δ) (hb : Bulk δ Λ x y)
    (hne : k ≠ 0 ∨ a ≠ 0) (I : Finset (Edge → J)) (hi : ∀ z ∈ I, A.allowed x y k a z) :
    (∑ z ∈ I, A.weight z) ≤
      2^(roots x y A.marked).card * (6 * exp (-(log 2)*(δ*radius x y))) * K^A.marked.card * Z := by
  choose! B hB hM hr hδ ha using fun z (h : z ∈ I) => A.source hd hb hne (hi z h)
  let S := I.image B
  have hh : (I : Set (Edge → J)).MapsTo B S := fun _ he => mem_image_of_mem _ he
  have hS : (∑ b ∈ S, c^b.card) ≤
      2^(roots x y A.marked).card * (6 * exp (-(log 2)*(δ*radius x y))) :=
    rooted_sum hs.1 hc S (by
      intro b he; obtain ⟨z,hz,rfl⟩ := mem_image.mp he; exact ⟨hr z hz,hδ z hz⟩)
  rw [← sum_fiberwise_of_maps_to hh]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS
    (pow_nonneg (by linarith [hs.2.1]) _)) hz.1.le)
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro b he
  obtain ⟨z,hi,rfl⟩ := mem_image.mp he
  refine A.source_sum hs hz _ _ ((hB z hi).trans (filter_subset _ _)) (hM _ hi) ?_
  intro u h
  obtain ⟨hu,he⟩ := mem_filter.mp h
  rw [← he]
  exact ⟨hB u hu,ha _ hu⟩

/-- The Fourier input required by the combinatorial estimate. The
denominator dominates every finite source-free partial sum. The upper
comparison for the numerator uses the supremum of finite partial sums,
stated in elimination form. -/
def Expansion (F : Corr) (k : V) (a δ : ℝ) :=
  ∃ c K : ℝ, ∃ M : ℕ, c ≤ 1/32768 ∧ 1 ≤ K ∧
  ∀ Λ x y, Bulk δ Λ x y → ∃ A : Current (T × ℤ) Λ, ∃ Z : ℝ,
    A.marked.card ≤ M ∧ A.Small c K ∧ A.Denom Z ∧
    ∀ U : ℝ, (∀ I : Finset (Edge → T × ℤ), (∀ z ∈ I, A.allowed x y k a z) →
      (∑ z ∈ I, A.weight z) ≤ U*Z) → F Λ x y ≤ U

theorem exp_of_expansion {F : Corr} (hd : Valid δ) (hne : k ≠ 0 ∨ a ≠ 0)
    (h : Expansion F k a δ) : ExpUpper (Bulk δ) F := by
  obtain ⟨c,K,M,hc,hK,h⟩ := h
  have hp : 0 < K := one_pos.trans_le hK
  refine ⟨2^(12+M) * 6 * K^M,log 2 * δ,by positivity,
    mul_pos (log_pos (by norm_num)) hd.1,?_⟩
  intro Λ x y hb
  obtain ⟨A,Z,hm,hs,hz,hu⟩ := h Λ x y hb
  apply hu
  intro I hi
  have ht : (roots x y A.marked).card ≤ 12+M := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add _ hm
    apply (card_union_le _ _).trans
    rw [star_size,star_size]
  apply (A.partial_bound hs hc hz hd hb hne I hi).trans
  apply mul_le_mul_of_nonneg_right _ hz.1.le
  rw [show 2^(12+M) * 6 * K^M * exp (-(log 2 * δ) * radius x y) =
      2^(12+M) * (6 * exp (-(log 2)*(δ*radius x y))) * K^M by
        rw [neg_mul_eq_neg_mul,mul_assoc (-(log 2))]; ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht)
    (by positivity)) (pow_le_pow_right₀ hK hm) (by positivity) (by positivity)

def FourierInput : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w E β : ℝ, 0 < w → 0 < E → 0 < β →
    β*(1+E) < ε → ∀ δ, Valid δ →
    Expansion (fun Λ x y => pinned Λ w E β (theta x y)) 0 (2*π) δ ∧
    ∀ v, Wave v → Expansion (fun Λ x y => pinned Λ w E β (pos v x y)) v 0 δ

theorem liquid_of_fourier (h : FourierInput) : H := by
  obtain ⟨ε,he,h⟩ := h
  refine ⟨ε,he,?_⟩
  intro w E β hw hE hb ht δ hd
  obtain ⟨h₁,h₂⟩ := h w E β hw hE hb ht δ hd
  constructor
  · obtain ⟨C,t,hC,ht',hu⟩ := exp_of_expansion hd (.inr (by positivity)) h₁
    exact ⟨C,t,hC,ht',fun Λ x y hxy => (pin_Q hxy.1 hw hE hb
      (angular Λ p x y) (theta x y) (angular_eq _ _ _)).trans (hu Λ x y hxy)⟩
  · intro v hv
    obtain ⟨C,t,hC,ht',hu⟩ := exp_of_expansion hd (.inl hv.2) (h₂ v hv)
    refine ⟨C,t,hC,ht',?_⟩
    intro Λ x y hxy
    obtain ⟨F,hF⟩ := position_eq (Λ := Λ) x y hv.1
    exact (pin_Q hxy.1 hw hE hb F (pos v x y) hF).trans (hu Λ x y hxy)

end Melting.Hot
