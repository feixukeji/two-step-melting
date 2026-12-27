import Melting.Upper.Blocks
import Melting.SupportCount

/-! Counting the marked faces and the uncovered selected edges of §4.4.
The exploration bound is shared with the liquid estimate. -/
noncomputable section
open Orientation Finset Real Melting.Tree
namespace Melting.Upper

def fringe (S : Finset Edge) := S.image leftFace ∪ S.image rightFace
lemma fringe_card (S : Finset Edge) : (fringe S).card ≤ 2 * S.card :=
  (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add card_image_le card_image_le)

structure Decorated {P : Type} (A : Polymer P T) where
  support : P → Finset Edge
  marked : P → Finset Face
  selected : P → Finset Edge
  injective : Function.Injective fun i => (marked i,selected i)
  adjacent : ∀ i, marked i ⊆ fringe (support i)
  subset : ∀ i, selected i ⊆ support i
  size : ∀ i, (support i).card = A.size i
  cover : ∀ i, A.size i ≤ 3*(marked i).card + (selected i).card
  rooted : ∀ i, ∀ x ∈ A.sites i, Hot.Rooted Hot.neighbors (starEdges x) (support i)

variable {P : Type} {A : Polymer P T} (d : Decorated A)

lemma Decorated.fiber (D : Finset P) (S : Finset Edge) :
    (D.filter fun i => d.support i = S).card ≤ 8^S.card := by
  let f := fun i => (d.marked i,d.selected i)
  have hm : Set.MapsTo f ↑(D.filter fun i => d.support i = S) ↑((fringe S).powerset ×ˢ S.powerset) := by
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact mem_product.mpr ⟨mem_powerset.mpr (d.adjacent i),mem_powerset.mpr (d.subset i)⟩
  apply (card_le_card_of_injOn f hm d.injective.injOn).trans
  rw [card_product,card_powerset,card_powerset,← pow_add,show (8:ℕ) = 2^3 by decide,← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by have := fringe_card S; omega)

include d in
lemma decorated_count (x : T) (D : Finset P) (n : ℕ)
    (hd : ∀ i ∈ D, x ∈ A.sites i ∧ A.size i = n) : D.card ≤ 64 * 32768^n := by
  let S := D.image d.support
  have hh (s : Finset Edge) (hs : s ∈ S) :
      s.card = n ∧ Hot.Rooted Hot.neighbors (starEdges x) s := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact ⟨(d.size i).trans (hd i hi).2,d.rooted i x (hd i hi).1⟩
  have h := Hot.count_with_marks (starEdges x) n S hh
  rw [star_size] at h
  have hm : Set.MapsTo d.support ↑D ↑S := fun _ hi => mem_image_of_mem _ hi
  rw [card_eq_sum_card_fiberwise hm]
  apply (sum_le_card_nsmul _ _ (8^n) (fun s hs => (d.fiber D s).trans_eq
    (by rw [(hh s hs).1]))).trans
  rw [smul_eq_mul]
  apply (Nat.mul_le_mul_right _ h).trans
  rw [mul_assoc,← mul_pow]
  exact le_rfl

/-- Required smallness per support edge. -/
def activity := (1/33554432:ℝ) / exp 8
lemma activity_pos : 0 < activity := by unfold activity; positivity

include d in
lemma budget_bound {i : P} (hi : A.bound i ≤
    (activity^3)^(d.marked i).card * activity^(d.selected i).card) :
    A.budget 8 i ≤ (1/33554432:ℝ)^A.size i := by
  have he : activity ≤ 1 := by
    rw [activity,div_le_one (exp_pos _)]
    linarith [add_one_le_exp 8]
  rw [← pow_mul,← pow_add] at hi
  have hp := hi.trans (pow_le_pow_of_le_one activity_pos.le he (d.cover i))
  unfold Polymer.budget
  apply (mul_le_mul_of_nonneg_right hp (exp_nonneg _)).trans
  rw [mul_comm 8,exp_nat_mul,← mul_pow,activity,div_mul_cancel₀ _ (exp_pos _).ne']

include d in
theorem decorated_small (D : Finset P)
    (h : ∀ i ∈ D, A.bound i ≤ (activity^3)^(d.marked i).card * activity^(d.selected i).card) :
    A.Small D (1/8) := by
  classical
  refine ⟨by norm_num,le_rfl,fun x => ?_⟩
  let S := A.atSite D x
  let N := S.image A.size
  have h0 : 0 ∉ N := by
    intro hz
    obtain ⟨i,_,hi⟩ := mem_image.mp hz
    have := A.pos i
    omega
  have hn (i) (hi : i ∈ S) : A.size i ∈ N := mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hn]
  calc
    _ ≤ ∑ n ∈ N, 64 * (1/1024:ℝ)^n := by
      apply sum_le_sum
      intro n _
      let R := S.filter fun i => A.size i = n
      have hc := decorated_count d x R n (by
        intro i hi
        obtain ⟨hi,hn⟩ := mem_filter.mp hi
        exact ⟨(mem_filter.mp hi).2,hn⟩)
      have hb (i) (hi : i ∈ R) : A.budget 8 i ≤ (1/33554432:ℝ)^n := by
        obtain ⟨hS,he⟩ := mem_filter.mp hi
        rw [← he]
        exact budget_bound d (h i (mem_filter.mp hS).1)
      apply (sum_le_card_nsmul _ _ _ hb).trans
      rw [nsmul_eq_mul]
      have hc' : (R.card:ℝ) ≤ 64*32768^n := by exact_mod_cast hc
      apply (mul_le_mul_of_nonneg_right hc' (by positivity :
        0 ≤ (1/33554432:ℝ)^n)).trans
      rw [mul_assoc,← mul_pow]
      norm_num
    _ ≤ _ := by
      rw [← mul_sum]
      have hle := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/1024)
        (by norm_num)).sum_le_tsum (insert 0 N) (by intros; positivity)
      rw [sum_insert h0,pow_zero,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
      linarith

end Melting.Upper
