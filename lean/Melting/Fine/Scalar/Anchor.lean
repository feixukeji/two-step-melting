import Melting.Fine.Scalar.Recover
import Melting.Fine.Scalar.Match

/-! Relative rotations on interior clusters and zero boundary values
on clusters which reach the exterior. -/
noncomputable section
open Orientation Finset Real Melting.Upper.Block
open Melting.Upper (grid_le grid_self grid_triangle grid_symm square mem_square endpoints link)
open Melting.Fine.Upper (SetE Connected parts part_mem)
open scoped Classical
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid

variable {A : SetE} {n : ℕ} {w β : ℝ}

def verts (A : SetE) := A.biUnion endpoints

lemma tail_grid (e : Edge) : ρ e.1 (tail e) ≤ 1 := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp [tail,grid_le,a]

lemma head_grid (e : Edge) : ρ e.1 (head e) ≤ 1 := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp [head,grid_le,a,b]

lemma cluster_dist (hc : Connected A) {e : Edge} (he : e ∈ A) {y : T} (hy : y ∈ verts A) :
    ρ e.1 y ≤ A.card+1 := by
  have hr : Hot.Rooted Hot.neighbors (starEdges (tail e)) A := by
    intro S hs hn
    rcases hc.2 _ he _ hs hn with ⟨i,hi,hh⟩|h
    · rw [mem_singleton.mp hh] at hi
      exact .inl ⟨e,hi,(star_end _ _).mpr (.inl rfl)⟩
    · exact .inr h
  have ht := Melting.Upper.rooted_grid hr hy
  exact (grid_triangle _ (tail e) _).trans (by have := tail_grid e; omega)

lemma verts_nonempty (h : Connected A) : (verts A).Nonempty := by
  obtain ⟨e,he⟩ := h.1
  exact ⟨tail e,mem_biUnion.mpr ⟨e,he,by simp [endpoints]⟩⟩

def corner (A : SetE) : T :=
  if h : (verts A).Nonempty then
    ((exists_min_image _ Prod.fst h).choose.1,(exists_min_image _ Prod.snd h).choose.2)
  else 0

lemma corner_spec (h : Connected A) :
    (∃ y ∈ verts A, y.1 = (corner A).1) ∧ (∃ y ∈ verts A, y.2 = (corner A).2) ∧
    ∀ y ∈ verts A, (corner A).1 ≤ y.1 ∧ (corner A).2 ≤ y.2 := by
  have hn := verts_nonempty h
  have h₁ := (exists_min_image _ Prod.fst hn).choose_spec
  have h₂ := (exists_min_image _ Prod.snd hn).choose_spec
  rw [corner,dite_eq_left hn]
  exact ⟨⟨_,h₁.1,rfl⟩,⟨_,h₂.1,rfl⟩,fun y hy => ⟨h₁.2 y hy,h₂.2 y hy⟩⟩

def anchor (n : ℕ) (A : SetE) : T :=
  if h : verts A ⊆ domain n then corner A
  else
    let x := (not_subset.mp h).choose
    if x.1 < 0 then x-a else x

lemma anchor_spec (hc : Connected A) (n : ℕ) :
    (∀ e ∈ A, ρ e.1 (anchor n A) ≤ A.card+2) ∧
    (verts A ⊆ domain n ∨ (anchor n A,0) ∉ edges (domain n)) := by
  by_cases hh : verts A ⊆ domain n
  · rw [anchor,dite_eq_left hh]
    refine ⟨fun e he => ?_,.inl hh⟩
    obtain ⟨⟨y,hy,hy'⟩,⟨z,hz,hz'⟩,_⟩ := corner_spec hc
    have h₁ := (grid_le.mp (cluster_dist hc he hy)).1
    have h₂ := (grid_le.mp (cluster_dist hc he hz)).2
    rw [grid_le,← hy',← hz']
    omega
  rw [anchor,dite_eq_right hh]
  let x := (not_subset.mp hh).choose
  have hx : x ∈ verts A ∧ x ∉ domain n := (not_subset.mp hh).choose_spec
  have h₁ : ρ x (if x.1 < 0 then x-a else x) ≤ 1 := by
    split <;> norm_num [grid_le,a]
  refine ⟨fun e he => (grid_triangle _ x _).trans
    (by exact Nat.add_le_add (cluster_dist hc he hx.1) h₁ |>.trans (by omega)),.inr ?_⟩
  have hn := hx.2
  change ((if x.1 < 0 then x-a else x),0) ∉ edges (domain n)
  split <;> simp [edge_mem_iff,domain,box_mem,head,tail,a] at hn ⊢ <;> omega

def fill (n : ℕ) : Output n →ₗ[ℝ] Sheet where
  toFun v x i := if h : x ∈ pad n then v (⟨x,h⟩,i) else 0
  map_add' _ _ := by funext x i; simp; split <;> simp
  map_smul' _ _ := by funext x i; simp

lemma filled (v : Output n) (x : ↥(pad n)) (i : Channel) : fill n v x i = v (x,i) := by
  simp [fill,x.prop]

lemma fill_energy (X : Bonds n) : fill n (energyMap n w β X) = out w β (extendB _ X) := by
  funext x i
  by_cases hx : x ∈ pad n
  · exact filled _ ⟨x,hx⟩ _
  have he (i : Fin 3) : (x,i) ∉ edges (domain n) :=
    fun h => hx (mem_product.mp (edge_in n h)).1
  have hf (j : Bool) : (x,j) ∉ faces (domain n) :=
    fun h => hx (mem_product.mp (face_in n h)).1
  cases i
  · simp [fill,hx,out,P,inactive X _ (he _),dot]
  · simp [fill,hx,out,inactive_curl _ (inactive X) _ (hf _),coord]

def recovered (hw : 0 < w) (hb : 0 < β) (n : ℕ) (A : SetE) (v : Output n) (e : Edge) :=
  restore hw hb (anchor n A) e (fill n v)

theorem recover_gradient (hw : 0 < w) (hb : 0 < β) (hc : Connected A) (v : Bonds n) :
    ∃ z : Disp (domain n), ∀ e ∈ A,
      link z e + recovered hw hb n A (energyMap n w β v) e = offsets v e := by
  let X := extendB (domain n) v
  let c := twist X (anchor n A,0)
  let z : Disp (domain n) := fun i => c • Strain.coords (J (lat i))
  have hz (x) (hx : x ∈ verts A) : zeroExtend z x = c • Strain.coords (J (lat x)) := by
    by_cases h : x ∈ domain n
    · simp [zeroExtend,h,z]
    have he := (anchor_spec hc n).2.resolve_left (fun hh => h (hh hx))
    have h₀ : c = 0 := by simp [c,twist,X,inactive v _ he,dot]
    simp [zeroExtend,h,h₀]
  refine ⟨z,fun e he => ?_⟩
  have hh : link z e = c • Strain.coords (J (dir e)) := by
    rw [link,hz _ (mem_biUnion.mpr ⟨e,he,by simp [endpoints]⟩),
      hz _ (mem_biUnion.mpr ⟨e,he,by simp [endpoints]⟩),← smul_sub,← map_sub,dir,lat_sub]
    congr 2
    ext <;> simp [J]; ring
  rw [hh,recovered,fill_energy,restore_eq]
  exact add_sub_cancel _ _

def neighborhood (n : ℕ) (A : SetE) : Finset (Index n) :=
  univ.filter fun i => ∃ e ∈ A, ρ e.1 i.1 ≤ A.card+6

lemma recover_bound (hw : 0 < w) (hb : 0 < β) (hc : Connected A) (v : Output n) (e) (he : e ∈ A) :
    ‖recovered hw hb n A v e‖ ≤ 5000*((A.card:ℝ)+3)*costScale w β*loc (neighborhood n A) v := by
  have ht := (anchor_spec hc n).1 e he
  have hh : ∀ z, ρ e.1 z ≤ A.card+2+4 → ∀ i, |fill n v z i| ≤ loc (neighborhood n A) v := by
    intro z hz i
    by_cases hm : z ∈ pad n
    · rw [filled v ⟨z,hm⟩]
      exact loc_entry (mem_filter.mpr ⟨mem_univ _,e,he,hz⟩) v
    simpa [fill,hm] using loc_nn (neighborhood n A) v
  simpa [recovered,add_assoc,show (2:ℝ)+1 = 3 by norm_num] using
    restore_bound hw hb _ _ _ (loc_nn _ _) ht hh

end Melting.Fine.Scalar
