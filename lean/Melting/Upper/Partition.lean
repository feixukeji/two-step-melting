import Melting.Deletion

/-! Exact grouping into vertex components. The atoms can be marked faces
or selected edges. This is the compatible-subset identity, before any
expansion of its logarithm. -/
noncomputable section
open Finset
namespace Melting.Upper
open Melting.Tree
open scoped Classical

variable {I X P : Type} [DecidableEq I] [DecidableEq X] [DecidableEq P]

def connected (σ : I → Finset X) (A : Finset I) :=
  A.Nonempty ∧ ∀ B C : Finset I, A = B ∪ C →
    Disjoint (B.biUnion σ) (C.biUnion σ) → B = ∅ ∨ C = ∅

structure Components (σ : I → Finset X) (U : Finset I)
    (A : Polymer P X) (D : Finset P) where
  body : P → Finset I
  present : ∀ i ∈ D, body i ⊆ U
  sites : ∀ i ∈ D, A.sites i = (body i).biUnion σ
  injective : Function.Injective body
  conn : ∀ i ∈ D, connected σ (body i)
  full : ∀ S ⊆ U, connected σ S → ∃ i ∈ D, body i = S
  nz : ∀ i ∈ U, (σ i).Nonempty

namespace Components
variable {σ : I → Finset X} {U : Finset I} {A : Polymer P X} {D : Finset P}
  (H : Components σ U A D)

lemma exists_parts (S : Finset I) (hS : S ⊆ U) :
    ∃ R ⊆ D, A.compatible R ∧ R.biUnion H.body = S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅,empty_subset _,by simp [Polymer.compatible],by simp⟩
    by_cases hc : connected σ S
    · obtain ⟨i,hi,he⟩ := H.full S hS hc
      exact ⟨{i},singleton_subset_iff.mpr hi,
        by simp [Polymer.compatible],by simp [he]⟩
    unfold connected at hc
    push Not at hc
    obtain ⟨B,C,rfl,hd,hb,hc⟩ := hc hs
    have hd' : Disjoint B C := by
      apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨x,hx⟩ := H.nz i (hS (mem_union_left _ hi))
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,hi,hx⟩) (mem_biUnion.mpr ⟨i,hj,hx⟩)
    have hB : B ⊂ B ∪ C := by
      obtain ⟨i,hi⟩ := hc
      exact ⟨subset_union_left,fun h => disjoint_left.mp hd' (h (mem_union_right _ hi)) hi⟩
    have hC : C ⊂ B ∪ C := by
      obtain ⟨i,hi⟩ := hb
      exact ⟨subset_union_right,fun h => disjoint_left.mp hd' hi (h (mem_union_left _ hi))⟩
    obtain ⟨R,hr,h₁,rfl⟩ := ih B hB (hB.1.trans hS)
    obtain ⟨T,ht,h₂,rfl⟩ := ih C hC (hC.1.trans hS)
    have sep (i) (hi : i ∈ R) (j) (hj : j ∈ T) : Disjoint (A.sites i) (A.sites j) := by
      rw [H.sites i (hr hi),H.sites j (ht hj)]
      exact hd.mono (biUnion_subset_biUnion_of_subset_left σ (subset_biUnion_of_mem _ hi))
        (biUnion_subset_biUnion_of_subset_left σ (subset_biUnion_of_mem _ hj))
    refine ⟨R ∪ T,union_subset hr ht,?_,union_biUnion⟩
    intro i hi j hj hne
    rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with g|g
    · exact h₁ _ h _ g hne
    · exact sep _ h _ g
    · exact (sep _ g _ h).symm
    · exact h₂ _ h _ g hne

omit [DecidableEq P] in
lemma part_included {R : Finset P} (hr : R ⊆ D) (hc : A.compatible R)
    {S : Finset I} (hs : connected σ S) (hS : S ⊆ R.biUnion H.body) :
    ∃ i ∈ R, S ⊆ H.body i := by
  obtain ⟨a,ha⟩ := hs.1
  obtain ⟨i,hi,hai⟩ := mem_biUnion.mp (hS ha)
  have hd : Disjoint ((S ∩ H.body i).biUnion σ) ((S \ H.body i).biUnion σ) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,hux⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,hvx⟩ := mem_biUnion.mp hy
    obtain ⟨j,hj,hvj⟩ := mem_biUnion.mp (hS (mem_sdiff.mp hv).1)
    have hne : i ≠ j := by rintro rfl; exact (mem_sdiff.mp hv).2 hvj
    have h := hc i hi j hj hne
    rw [H.sites _ (hr hi),H.sites _ (hr hj)] at h
    exact disjoint_left.mp h (mem_biUnion.mpr ⟨u,(mem_inter.mp hu).2,hux⟩)
      (mem_biUnion.mpr ⟨v,hvj,hvx⟩)
  refine ⟨i,hi,?_⟩
  have he : S = (S ∩ H.body i) ∪ (S \ H.body i) := by ext; simp; tauto
  rcases hs.2 _ _ he hd with h|h
  · exact False.elim ((nonempty_iff_ne_empty.mp ⟨a,mem_inter.mpr ⟨ha,hai⟩⟩) h)
  · exact sdiff_eq_empty_iff_subset.mp h

omit [DecidableEq P] in
lemma parts_sub {R T : Finset P} (hr : R ⊆ D) (ht : T ⊆ D)
    (hc : A.compatible R) (hd : A.compatible T)
    (he : R.biUnion H.body = T.biUnion H.body) : R ⊆ T := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := H.part_included ht hd (H.conn i (hr hi))
    ((subset_biUnion_of_mem _ hi).trans_eq he)
  obtain ⟨k,hk,hjk⟩ := H.part_included hr hc (H.conn j (ht hj))
    ((subset_biUnion_of_mem _ hj).trans_eq he.symm)
  have hik : i = k := by
    by_contra hne
    obtain ⟨a,ha⟩ := (H.conn i (hr hi)).1
    obtain ⟨x,hx⟩ := H.nz a (H.present i (hr hi) ha)
    have h := hc _ hi _ hk hne
    rw [H.sites _ (hr hi),H.sites _ (hr hk)] at h
    exact disjoint_left.mp h (mem_biUnion.mpr ⟨a,ha,hx⟩)
      (mem_biUnion.mpr ⟨a,hjk (hij ha),hx⟩)
  subst k
  exact (H.injective (Subset.antisymm hij hjk)).symm ▸ hj

lemma group_sum {M : Type} [AddCommMonoid M] (W : Finset I → M) (f : Finset P → M)
    (h : ∀ R ⊆ D, A.compatible R → W (R.biUnion H.body) = f R) :
    ∑ S ∈ U.powerset, W S = ∑ R ∈ D.powerset, if A.compatible R then f R else 0 := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun R _ => R.biUnion H.body)
  · intro R hr
    exact mem_powerset.mpr (biUnion_subset.mpr fun i hi =>
      H.present i (mem_powerset.mp (mem_filter.mp hr).1 hi))
  · intro R hr T ht he
    obtain ⟨hr,hc⟩ := mem_filter.mp hr
    obtain ⟨ht,hd⟩ := mem_filter.mp ht
    exact Subset.antisymm (H.parts_sub (mem_powerset.mp hr) (mem_powerset.mp ht) hc hd he)
      (H.parts_sub (mem_powerset.mp ht) (mem_powerset.mp hr) hd hc he.symm)
  · intro S hs
    obtain ⟨R,hr,hc,he⟩ := H.exists_parts S (mem_powerset.mp hs)
    exact ⟨R,mem_filter.mpr ⟨mem_powerset.mpr hr,hc⟩,he⟩
  · intro R hr
    obtain ⟨hr,hc⟩ := mem_filter.mp hr
    exact (h _ (mem_powerset.mp hr) hc).symm

end Components
end Melting.Upper
