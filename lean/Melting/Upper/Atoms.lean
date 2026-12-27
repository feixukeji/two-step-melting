import Melting.Upper.Triangular
import Melting.Upper.Group
import Melting.Components
import Mathlib.Data.Finset.Sum

/-! Marked-face and selected-edge labels on the finite triangular graph.
A covered face contributes exactly its active sides. -/
noncomputable section
open Orientation Finset
namespace Melting.Upper

abbrev Label := Face ⊕ Edge
def alphabet (Λ : Region) := (faces Λ).disjSum (edges Λ)
def sides (Λ : Region) : Label → Finset Edge
  | .inl f => cover Λ {f}
  | .inr e => {e}
def endpoints (e : Edge) : Finset T := {tail e,head e}
def vertices (Λ : Region) (i : Label) := (sides Λ i).biUnion endpoints
def bonds (Λ : Region) (S : Finset Label) := S.biUnion (sides Λ)

lemma endpoints_star (x : T) (e : Edge) : x ∈ endpoints e ↔ e ∈ starEdges x := by
  simp [endpoints,star_end]

lemma sign_sides (f : Face) (e : Edge) :
    sign f e ≠ 0 ↔ if f.2 then e ∈ ({(f.1,0),(f.1,1),(f.1,2)} : Finset Edge)
      else e ∈ ({(f.1+a,1),(f.1+b,0),(f.1,2)} : Finset Edge) := by
  obtain ⟨x,l⟩ := f
  obtain ⟨y,i⟩ := e
  fin_cases i <;> cases l <;> simp [sign,leftFace,rightFace,eq_sub_iff_add_eq,eq_comm]

lemma sides_neighbors (Λ : Region) (i : Label) (e : Edge) (he : e ∈ sides Λ i)
    (j : Edge) (hj : j ∈ sides Λ i) : e ∈ Hot.neighbors j := by
  cases i with
  | inr => simp [sides] at he hj; subst_vars; simp [Hot.neighbors,star_end]
  | inl f =>
    obtain ⟨x,l⟩ := f
    cases l <;> simp [sides,cover,sign_sides] at he hj <;>
      rcases he.2 with rfl|rfl|rfl <;> rcases hj.2 with rfl|rfl|rfl <;>
      simp [Hot.neighbors,star_end,head,tail,add_comm,add_left_comm]

lemma sides_nonempty (Λ : Region) (i : Label) (hi : i ∈ alphabet Λ) : (sides Λ i).Nonempty := by
  cases i with
  | inr => simp [sides]
  | inl f =>
    obtain ⟨x,k⟩ := f
    simp only [alphabet,inl_mem_disjSum] at hi
    cases k
    · rcases (face_down Λ x).mp hi with h|h|h
      · exact ⟨(x+b,0),by simp [sides,cover,sign_sides,edge_mem_iff,head,h]⟩
      · exact ⟨(x+b,0),by simp [sides,cover,sign_sides,edge_mem_iff,tail,h]⟩
      · exact ⟨(x+a,1),by simp [sides,cover,sign_sides,edge_mem_iff,tail,h]⟩
    · rcases (face_up Λ x).mp hi with h|h|h
      · exact ⟨(x,0),by simp [sides,cover,sign_sides,edge_mem_iff,tail,h]⟩
      · exact ⟨(x,0),by simp [sides,cover,sign_sides,edge_mem_iff,head,h]⟩
      · exact ⟨(x,1),by simp [sides,cover,sign_sides,edge_mem_iff,head,h]⟩

lemma vertices_nonempty (Λ : Region) (i : Label) (hi : i ∈ alphabet Λ) :
    (vertices Λ i).Nonempty := by
  obtain ⟨e,he⟩ := sides_nonempty Λ i hi
  exact ⟨tail e,mem_biUnion.mpr ⟨e,he,by simp [endpoints]⟩⟩

lemma bonds_eq (Λ : Region) (S : Finset Label) :
    bonds Λ S = cover Λ S.toLeft ∪ S.toRight := by
  ext e
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
    cases i with
    | inl f =>
      simp [sides,cover] at he
      exact mem_union_left _ (mem_filter.mpr ⟨he.1,f,mem_toLeft.mpr hi,he.2⟩)
    | inr a =>
      simp [sides] at he
      subst e
      exact mem_union_right _ (mem_toRight.mpr hi)
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨he,f,hf,hs⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨.inl f,mem_toLeft.mp hf,by simp [sides,cover,he,hs]⟩
    · exact mem_biUnion.mpr ⟨.inr e,mem_toRight.mp h,by simp [sides]⟩

lemma vertices_eq (Λ : Region) (S : Finset Label) :
    S.biUnion (vertices Λ) = (bonds Λ S).biUnion endpoints := by
  ext x
  simp [bonds,vertices]
  grind

lemma bonds_rooted {Λ : Region} {S : Finset Label} (hc : connected (vertices Λ) S)
    (x : T) (hx : x ∈ S.biUnion (vertices Λ)) :
    Hot.Rooted Hot.neighbors (starEdges x) (bonds Λ S) := by
  classical
  intro D hd hn
  by_cases he : ∃ e ∈ D, ∃ j ∈ bonds Λ S, j ∉ D ∧ e ∈ Hot.neighbors j
  · exact Or.inr he
  left
  let B := S.filter fun i => ∃ e ∈ D, e ∈ sides Λ i
  have hb (i : Label) (hi : i ∈ B) : sides Λ i ⊆ D := by
    obtain ⟨hs,e,he',hi'⟩ := mem_filter.mp hi
    intro j hj
    by_contra hj'
    exact he ⟨e,he',j,mem_biUnion.mpr ⟨i,hs,hj⟩,hj',sides_neighbors Λ i e hi' j hj⟩
  have hc' (i : Label) (hi : i ∈ S \ B) (j) (hj : j ∈ sides Λ i) : j ∉ D := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    exact fun h => hn (mem_filter.mpr ⟨hs,j,h,hj⟩)
  have hs : Disjoint (B.biUnion (vertices Λ)) ((S \ B).biUnion (vertices Λ)) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨i,hi,h₁⟩ := mem_biUnion.mp hy
    obtain ⟨j,hj,h₂⟩ := mem_biUnion.mp hy'
    obtain ⟨e,he',h₃⟩ := mem_biUnion.mp h₁
    obtain ⟨f,hf,h₄⟩ := mem_biUnion.mp h₂
    refine he ⟨e,hb i hi he',f,mem_biUnion.mpr ⟨j,(mem_sdiff.mp hj).1,hf⟩,
      hc' j hj f hf,?_⟩
    rw [endpoints_star] at h₃
    simp only [endpoints,mem_insert,mem_singleton] at h₄
    rcases h₄ with rfl|rfl
    · exact mem_union_left _ h₃
    · exact mem_union_right _ h₃
  have hu : S = B ∪ (S \ B) := (union_sdiff_of_subset (filter_subset _ _)).symm
  rcases hc.2 _ _ hu hs with h|h
  · obtain ⟨e,he'⟩ := hn
    obtain ⟨i,hi,he''⟩ := mem_biUnion.mp (hd he')
    have : i ∈ B := mem_filter.mpr ⟨hi,e,he',he''⟩
    simp [h] at this
  · obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hx
    obtain ⟨e,he',he''⟩ := mem_biUnion.mp hi'
    exact ⟨e,hb i (sdiff_eq_empty_iff_subset.mp h hi) he',(endpoints_star _ _).mp he''⟩

end Melting.Upper
