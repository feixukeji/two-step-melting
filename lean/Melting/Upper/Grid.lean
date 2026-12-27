import Melting.Upper.PositionUpper
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Square shells in coarse lattice coordinates and local volume bounds. -/
noncomputable section
open Orientation Finset Real
namespace Melting.Upper

def grid (x y : T) : ℕ := (boxDist x y).toNat

lemma grid_int (x y : T) : (grid x y:ℤ) = boxDist x y :=
  Int.toNat_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))

lemma grid_le {x y : T} {n : ℕ} :
    grid x y ≤ n ↔ |y.1-x.1| ≤ (n:ℤ) ∧ |y.2-x.2| ≤ (n:ℤ) := by
  rw [← Int.ofNat_le,grid_int,boxDist,max_le_iff]

@[simp] lemma grid_self (x : T) : grid x x = 0 := by simp [grid,boxDist]
lemma grid_symm (x y : T) : grid x y = grid y x := by
  simp only [grid,boxDist,abs_sub_comm x.1 y.1,abs_sub_comm x.2 y.2]

lemma grid_triangle (x y z : T) : grid x z ≤ grid x y + grid y z := by
  have h := grid_le.mp (le_refl (grid x y))
  have h' := grid_le.mp (le_refl (grid y z))
  rw [grid_le]; simp only [abs_le] at *; omega

lemma grid_edge (x : T) (e : Edge) :
    grid x (head e) ≤ grid x (tail e)+1 ∧ grid x (tail e) ≤ grid x (head e)+1 := by
  obtain ⟨h,h'⟩ := box_step x e
  rw [← grid_int,← grid_int] at h h'
  omega

lemma grid_neighbor (e : Edge) : grid (tail e) (head e) ≤ 1 := by
  simpa using (grid_edge (tail e) e).1

def square (x : T) (n : ℕ) := Block.squareAt x n
@[simp] lemma mem_square {x y : T} {n : ℕ} : y ∈ square x n ↔ grid x y ≤ n := by
  rw [square,Block.square_mem,grid_le]; rfl

lemma card_square (x : T) (n : ℕ) : (square x n).card = (2*n+1)^2 := by
  rw [square,Block.squareAt,card_product,Int.card_Icc,Int.card_Icc,pow_two]
  congr 1 <;> omega

lemma square_mono {m n : ℕ} (x : T) (h : m ≤ n) : square x m ⊆ square x n :=
  fun _ hx => mem_square.mpr ((mem_square.mp hx).trans h)

lemma hex_square (m : ℕ) : hex m ⊆ square 0 m := by
  intro x hx
  simp only [hex_mem] at hx
  rw [mem_square,grid_le]; simp; omega

lemma support_square (m : ℕ) (e : Edge) (he : e ∈ edges (hex m)) :
    tail e ∈ square 0 (m+1) ∧ head e ∈ square 0 (m+1) := by
  have hh := grid_edge 0 e
  rw [mem_square,mem_square]
  rcases (edge_mem_iff _ _).mp he with h | h
  · have := mem_square.mp (hex_square _ h); omega
  · have := mem_square.mp (hex_square _ h); omega

lemma part_square {m : ℕ} (i : Part (hex m)) (x : T) (h : x ∈ (polymers (hex m)).sites i) :
    x ∈ square 0 (m+1) := by
  change x ∈ i.val.biUnion (vertices _) at h
  rw [vertices_eq] at h
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
  rw [bonds_eq] at he
  have he' : e ∈ edges (hex m) := union_subset (cover_subset _ _)
    (subset_disjSum.mp (part_mem i).1).2 he
  have ht := support_square m e he'
  rw [endpoints_star,star_end] at hx
  rcases hx with rfl|rfl
  · exact ht.1
  · exact ht.2

lemma rooted_grid {S : Finset Edge} {x y : T}
    (hr : Hot.Rooted Hot.neighbors (starEdges x) S)
    (hy : y ∈ S.biUnion endpoints) : grid x y ≤ S.card := by
  let r := fun e => max (grid x (tail e)) (grid x (head e))
  have step (i : Fin (grid x y)) : ∃ e : ↥S, r e = i.val+1 := by
    let A := S.filter fun e => i.val < r e
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hy
    have h₀ : grid x y ≤ r e := by
      rw [endpoints_star,star_end] at h
      rcases h with rfl|rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hn : A.Nonempty := ⟨e,mem_filter.mpr ⟨he,i.isLt.trans_le h₀⟩⟩
    have near (a) (ha : a ∈ A) (u) (hu : a ∈ starEdges u) (hh : grid x u ≤ i.val) :
        ∃ j : ↥S, r j = i.val+1 := by
      obtain ⟨hh',hi⟩ := mem_filter.mp ha
      refine ⟨⟨a,hh'⟩,?_⟩
      have ht := grid_edge x a
      change r a = _
      rw [star_end] at hu
      unfold r at *
      rcases hu with rfl|rfl <;> omega
    rcases hr A (filter_subset _ _) hn with ⟨a,ha,hs⟩|⟨a,ha,j,hj,hj',ht⟩
    · exact near a ha x hs (by simp)
    have hp : r j ≤ i.val := le_of_not_gt fun h => hj' (mem_filter.mpr ⟨hj,h⟩)
    rcases mem_union.mp ht with ht|ht
    · exact near a ha _ ht ((le_max_left _ _).trans hp)
    · exact near a ha _ ht ((le_max_right _ _).trans hp)
  choose e he using step
  have hinj : Function.Injective e := by
    intro i j h
    have hh := he i
    rw [h,he] at hh
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective e hinj

lemma part_diameter {Λ : Region} (i : Part Λ) (x : T) (hx : x ∈ (polymers Λ).sites i)
    (y : T) (hy : y ∈ (polymers Λ).sites i) : grid x y ≤ (polymers Λ).size i := by
  change y ∈ i.val.biUnion (vertices Λ) at hy
  rw [vertices_eq] at hy
  exact rooted_grid ((decoration Λ).rooted i x hx) hy

end Melting.Upper
