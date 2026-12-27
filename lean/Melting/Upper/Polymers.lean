import Melting.Upper.Atoms
import Melting.Connected

/-! Verification of the smallness criterion for the actual alphabet of
all connected decorated components. Invalid decorations will have zero
weight and may stay in the auxiliary alphabet. -/
noncomputable section
open Orientation Finset Melting.Tree
open scoped Classical
namespace Melting.Upper

def alphabetParts (Λ : Region) :=
  (alphabet Λ).powerset.filter (connected (vertices Λ))

abbrev Part (Λ : Region) := ↥(alphabetParts Λ)

variable {Λ : Region}

lemma part_mem (p : Part Λ) : p.val ⊆ alphabet Λ ∧ connected (vertices Λ) p.val := by
  obtain ⟨ha,hb⟩ := mem_filter.mp p.prop
  exact ⟨mem_powerset.mp ha,hb⟩

lemma part_size_pos (p : Part Λ) : 1 ≤ (bonds Λ p.val).card := by
  obtain ⟨i,hi⟩ := (part_mem p).2.1
  exact card_pos.mpr (biUnion_nonempty.mpr
    ⟨i,hi,sides_nonempty Λ i ((part_mem p).1 hi)⟩)

lemma site_card (Λ : Region) (S : Finset Label) :
    (S.biUnion (vertices Λ)).card ≤ 2*(bonds Λ S).card := by
  rw [vertices_eq]
  apply card_biUnion_le.trans
  have hc (i : Edge) (_ : i ∈ bonds Λ S) : (endpoints i).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  simpa [mul_comm] using sum_le_sum hc

def major (S : Finset Label) := (activity^3)^S.toLeft.card * activity^S.toRight.card

def polymers (Λ : Region) : Polymer (Part Λ) T where
  sites p := p.val.biUnion (vertices Λ)
  size p := (bonds Λ p.val).card
  bound p := major p.val
  nonneg _ := by have := activity_pos; unfold major; positivity
  pos := part_size_pos
  card p := site_card Λ p.val

lemma site_nonempty (p : Part Λ) : ((polymers Λ).sites p).Nonempty := by
  obtain ⟨i,hi⟩ := (part_mem p).2.1
  exact biUnion_nonempty.mpr ⟨i,hi,vertices_nonempty Λ i ((part_mem p).1 hi)⟩

def splitParts (Λ : Region) : Components (vertices Λ) (alphabet Λ) (polymers Λ) univ where
  body := Subtype.val
  present i _ := (part_mem i).1
  sites _ _ := rfl
  injective := Subtype.val_injective
  conn i _ := (part_mem i).2
  full S hs hc := ⟨⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,hc⟩⟩,mem_univ _,rfl⟩
  nz := vertices_nonempty Λ

def decoration (Λ : Region) : Decorated (polymers Λ) where
  support i := bonds Λ i.val
  marked i := i.val.toLeft
  selected i := i.val.toRight
  injective := by
    intro i j h
    apply Subtype.ext
    obtain ⟨hl,hr⟩ := Prod.mk.inj h
    exact (toLeft_disjSum_toRight.symm.trans (by rw [hl,hr,toLeft_disjSum_toRight]))
  adjacent := by
    intro p f hf
    obtain ⟨e,he⟩ := sides_nonempty Λ (.inl f) ((part_mem p).1 (mem_toLeft.mp hf))
    have hs : e ∈ bonds Λ p.val := mem_biUnion.mpr ⟨.inl f,mem_toLeft.mp hf,he⟩
    simp [sides,cover] at he
    by_cases hl : f = leftFace e
    · exact mem_union_left _ (mem_image.mpr ⟨e,hs,hl.symm⟩)
    have hr : f = rightFace e := by
      by_contra h
      exact he.2 (by simp [sign,h,hl])
    exact mem_union_right _ (mem_image.mpr ⟨e,hs,hr.symm⟩)
  subset := fun p => by rw [bonds_eq]; exact subset_union_right
  size _ := rfl
  cover := by
    intro p
    change (bonds Λ p.val).card ≤ _
    rw [bonds_eq]
    have h := (subset_disjSum.mp (part_mem p).1).1
    exact (card_union_le _ _).trans (Nat.add_le_add_right (cover_card h) _)
  rooted := fun p x h => bonds_rooted (part_mem p).2 x h

theorem small (D : Finset (Part Λ)) : (polymers Λ).Small D (1/8) :=
  decorated_small (decoration Λ) D (fun _ _ => le_rfl)

/-- The §3 ordered-list estimate now applies with the same budget at
every site, independent of the number of coarse faces. -/
theorem list_bound (Λ : Region) (x : T) :
    (∑' n, (polymers Λ).listTotal x n) ≤ 1/8 :=
  (Polymer.connected_envelope x small).2.2

end Melting.Upper
