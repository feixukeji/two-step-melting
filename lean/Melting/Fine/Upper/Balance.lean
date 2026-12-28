import Melting.Fine.Upper.Parts
import Melting.Upper.Site
import Melting.Upper.Atoms

/-! Conservation from the site integral, with no equation on the exterior. -/
noncomputable section
open Orientation Real Finset
open Melting.Upper (endpoints link)
open Melting.Hot (off)
open scoped Classical
namespace Melting.Fine.Upper

def pair (n : T) (x : V) := (n.1:ℝ)*x.1 + n.2*x.2
@[simp] lemma pair_zero (x : V) : pair 0 x = 0 := by simp [pair]
@[simp] lemma pair_neg (n : T) (x : V) : pair (-n) x = -pair n x := by simp [pair]; ring
@[simp] lemma pair_z (n : T) : pair n 0 = 0 := by simp [pair]
lemma pair_sub (n : T) (x y : V) : pair n (x-y) = pair n x - pair n y := by
  simp [pair]; ring

def Balanced (Λ : Region) (A : SetE) (j : Flow) :=
  ∀ z : Disp Λ, ∑ e ∈ A, pair (j e) (link z e) = 0
def Allowed (Λ : Region) (j : Flow) :=
  (∀ e ∉ edges Λ, j e = 0) ∧ Balanced Λ (edges Λ) j

variable {Λ : Region} {S A : SetE} {j : Flow}
lemma Balanced.piece (h : Balanced Λ S j) (ha : Piece (occupied S j) A) :
    Balanced Λ A j := by
  let D := A.biUnion endpoints
  have he (e) (he : e ∈ occupied S j) (x) (hx : x ∈ endpoints e) : x ∈ D ↔ e ∈ A := by
    refine ⟨?_,fun h => mem_biUnion.mpr ⟨e,h,hx⟩⟩
    intro ht
    obtain ⟨f,hf,hfx⟩ := mem_biUnion.mp ht
    apply ha.2.2 e he f hf
    rw [Melting.Upper.endpoints_star] at hx
    simp only [endpoints,mem_insert,mem_singleton] at hfx
    rcases hfx with rfl|rfl
    · exact mem_union_left _ hx
    · exact mem_union_right _ hx
  intro z
  let w : Disp Λ := fun i => if i.val ∈ D then z i else 0
  have hw (x) : zeroExtend w x = if x ∈ D then zeroExtend z x else 0 := by
    unfold zeroExtend w
    split <;> simp
  have hh (e) (hs : e ∈ S) :
      pair (j e) (link w e) = if e ∈ A then pair (j e) (link z e) else 0 := by
    by_cases hz : j e = 0
    · simp [hz]
    have ht := he e (mem_filter.mpr ⟨hs,hz⟩)
    have ht₁ := ht (head e) (by simp [endpoints])
    have ht₂ := ht (tail e) (by simp [endpoints])
    by_cases hk : e ∈ A <;> simp [link,hw,ht₁,ht₂,hk]
  have hs : S.filter (fun e => e ∈ A) = A := by
    ext e
    simp only [mem_filter,and_iff_right_of_imp (fun he => (mem_filter.mp (ha.2.1 he)).1)]
  have H := h w
  rwa [sum_congr rfl hh,← sum_filter,hs] at H

lemma Allowed.flip (h : Allowed Λ j) (ha : Piece (occupied (edges Λ) j) A) :
    Allowed Λ (flip A j) := by
  refine ⟨fun e he => by simp [Fine.Upper.flip,h.1 e he],?_⟩
  intro z
  have hs : A ⊆ edges Λ := ha.2.1.trans (filter_subset _ _)
  have ht := h.2 z
  rw [← sum_sdiff hs,(h.2.piece ha) z,add_zero] at ht
  rw [← sum_sdiff hs,sum_congr rfl (g := fun e => pair (j e) (link z e))
    (fun e he => by rw [Fine.Upper.flip,ite_eq_right (mem_sdiff.mp he).2]),ht,zero_add,
    sum_congr rfl (g := fun e => -pair (j e) (link z e)) (fun e he => by
      rw [Fine.Upper.flip,ite_eq_left he,pair_neg]),sum_neg_distrib,(h.2.piece ha) z,neg_zero]

lemma Allowed.off (h : Allowed Λ j) (ha : Piece (occupied (edges Λ) j) A) :
    Allowed Λ (off A j) := by
  refine ⟨fun e he => by simp [Hot.off,h.1 e he],?_⟩
  intro z
  have hs : A ⊆ edges Λ := ha.2.1.trans (filter_subset _ _)
  have ht := h.2 z
  rw [← sum_sdiff hs,(h.2.piece ha) z,add_zero] at ht
  rw [← sum_sdiff hs,sum_congr rfl (g := fun e => pair (j e) (link z e))
    (fun e he => by rw [Hot.off,ite_eq_right (mem_sdiff.mp he).2]),ht,zero_add,
    sum_eq_zero (fun e he => by rw [Hot.off,ite_eq_left he,pair_zero])]

theorem Connected.oscillation (hc : Connected A) (H : T → ℝ) (u v : T)
    (hu : u ∈ A.biUnion endpoints) (hv : v ∈ A.biUnion endpoints) :
    |H u - H v| ≤ ∑ e ∈ A, |H (head e) - H (tail e)| := by
  let q := fun e : Edge => |H (head e) - H (tail e)|
  let good := fun B : SetE => ∀ x ∈ B.biUnion endpoints, |H x-H u| ≤ ∑ e ∈ B, q e
  obtain ⟨i,hi,hui⟩ := mem_biUnion.mp hu
  have step (e) (x y) (hx : x ∈ endpoints e) (hy : y ∈ endpoints e) : |H x-H y| ≤ q e := by
    simp only [endpoints,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [q,abs_sub_comm]
  let D := A.powerset.filter fun B => i ∈ B ∧ good B
  have hd : {i} ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),by simp,?_⟩
    intro x hx
    simp only [singleton_biUnion] at hx
    rw [sum_singleton]; exact step i x u hx hui
  obtain ⟨B,hB,hmax⟩ := exists_max_image D Finset.card ⟨_,hd⟩
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hB
  have hs := mem_powerset.mp h₁
  have he : A ⊆ B := by
    by_contra hn
    obtain ⟨e,he,hne⟩ := not_subset.mp hn
    rcases hc.2 _ hi (A \ B) sdiff_subset ⟨e,mem_sdiff.mpr ⟨he,hne⟩⟩ with
      ⟨f,hf,hfi⟩|⟨f,hf,k,hk,hk',hfk⟩
    · rw [mem_singleton.mp hfi] at hf
      exact (mem_sdiff.mp hf).2 h₂
    have hkb : k ∈ B := by_contra fun h => hk' (mem_sdiff.mpr ⟨hk,h⟩)
    have ht : ∃ z ∈ B.biUnion endpoints, z ∈ endpoints f := by
      rcases mem_union.mp hfk with hx|hx
      · exact ⟨tail k,mem_biUnion.mpr ⟨k,hkb,by simp [endpoints]⟩,
          (Melting.Upper.endpoints_star _ _).mpr hx⟩
      · exact ⟨head k,mem_biUnion.mpr ⟨k,hkb,by simp [endpoints]⟩,
          (Melting.Upper.endpoints_star _ _).mpr hx⟩
    obtain ⟨z,hz,hzf⟩ := ht
    obtain ⟨hf,hfb⟩ := mem_sdiff.mp hf
    apply (card_lt_card (ssubset_insert hfb)).not_ge
    apply hmax
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hf hs),
      mem_insert_of_mem h₂,?_⟩
    intro x hx
    rw [sum_insert hfb]
    rw [biUnion_insert] at hx
    rcases mem_union.mp hx with hx|hx
    · exact (abs_sub_le _ (H z) _).trans (add_le_add (step f x z hx hzf) (h₃ z hz))
    · exact (h₃ x hx).trans (le_add_of_nonneg_left (abs_nonneg _))
  rw [Subset.antisymm he hs] at hv ⊢
  rw [abs_sub_comm]
  exact h₃ v hv

end Melting.Fine.Upper
