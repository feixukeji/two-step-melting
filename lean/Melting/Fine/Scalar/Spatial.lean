import Melting.Fine.Scalar.Temperature

/-! Translations inside one box. No identification of different
finite noise spaces will be needed. -/
noncomputable section
open Orientation Real Finset MeasureTheory Melting.Upper.Block
open Melting.Fine.Upper (SetE Connected parts part_mem)
open Melting.Upper (grid_le grid_self grid_triangle grid_symm square mem_square endpoints link)
open scoped Classical
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid

lemma translate_perm {Λ S : Region} {t : T} (h : S ⊆ Λ) (ht : ∀ x ∈ S, x+t ∈ Λ) :
    ∃ p : Equiv.Perm ↥Λ, ∀ x : ↥Λ, x.val ∈ S → (p x).val = x.val+t := by
  let e : {x : ↥Λ // x.val ∈ S} ≃ {x : ↥Λ // x.val-t ∈ S} :=
    { toFun := fun x => ⟨⟨x.val.val+t,ht _ x.prop⟩,by simpa using x.prop⟩
      invFun := fun x => ⟨⟨x.val.val-t,h x.prop⟩,x.prop⟩
      left_inv := by intro x; ext <;> simp
      right_inv := by intro x; ext <;> simp }
  exact ⟨e.extendSubtype,fun x hx => by rw [e.extendSubtype_apply_of_mem _ hx]; rfl⟩

def trE (t : T) : Edge ≃ Edge := ⟨front t,back t,back_front t,front_back t⟩
def tr (t : T) := (trE t).finsetCongr
lemma tr_back (t : T) (A : SetE) : tr (-t) (tr t A) = A := by
  have he : tr (-t) = (tr t).symm := by
    have ht : trE (-t) = (trE t).symm := by ext e <;> simp [trE,front,back,sub_eq_add_neg]
    rw [tr,ht]; rfl
  rw [he,Equiv.symm_apply_apply]

lemma tr_mem (t : T) (e : Edge) (A : SetE) : front t e ∈ tr t A ↔ e ∈ A :=
  mem_map' (trE t).toEmbedding

lemma tr_exists {t : T} {e : Edge} {A : SetE} (he : e ∈ tr t A) :
    ∃ f ∈ A, front t f = e := mem_map.mp he

lemma tr_card (t : T) (A : SetE) : (tr t A).card = A.card := card_map _

lemma tr_tail (t : T) (e : Edge) : tail (front t e) = tail e+t := by
  have hh := back_tail t (front t e)
  rw [back_front] at hh
  exact (eq_sub_iff_add_eq.mp hh).symm
lemma tr_head (t : T) (e : Edge) : head (front t e) = head e+t := by
  have hh := back_head t (front t e)
  rw [back_front] at hh
  exact (eq_sub_iff_add_eq.mp hh).symm

lemma tr_verts (t x : T) (A : SetE) : x+t ∈ verts (tr t A) ↔ x ∈ verts A := by
  rw [verts,verts,mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨e,h,h'⟩
    obtain ⟨f,hf,rfl⟩ := tr_exists h
    exact ⟨f,hf,by simpa [endpoints,tr_head,tr_tail] using h'⟩
  · rintro ⟨e,h,h'⟩
    exact ⟨front t e,(tr_mem _ _ _).mpr h,by simpa [endpoints,tr_head,tr_tail] using h'⟩

lemma tr_conn {A : SetE} (t : T) (ha : Connected A) : Connected (tr t A) := by
  obtain ⟨i,hi⟩ := ha.1
  refine ⟨⟨_,(tr_mem t _ _).mpr hi⟩,?_⟩
  intro e he D hd hn
  obtain ⟨e,heA,rfl⟩ := tr_exists he
  let B := A.filter fun f => front t f ∈ D
  have hb : B.Nonempty := by
    obtain ⟨f,hf⟩ := hn
    obtain ⟨g,hg,rfl⟩ := tr_exists (hd hf)
    exact ⟨g,mem_filter.mpr ⟨hg,hf⟩⟩
  rcases ha.2 _ heA B (filter_subset _ _) hb with ⟨j,hj,h⟩|⟨j,hj,k,hk,hn,hjk⟩
  · rw [mem_singleton.mp h] at hj
    exact .inl ⟨_,(mem_filter.mp hj).2,mem_singleton_self _⟩
  · refine .inr ⟨_,(mem_filter.mp hj).2,_,(tr_mem _ _ _).mpr hk,
      fun h => hn (mem_filter.mpr ⟨hk,h⟩),?_⟩
    simpa [Hot.neighbors,star_end,tr_tail,tr_head] using hjk

lemma tr_corner {A : SetE} (t : T) (ha : Connected A) :
    corner (tr t A) = corner A+t := by
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩,h⟩ := corner_spec ha
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩,h'⟩ := corner_spec (tr_conn t ha)
  have hh (z) (hz : z ∈ verts (tr t A)) : z-t ∈ verts A :=
    (tr_verts t _ _).mp (by rwa [sub_add_cancel])
  have h₁ := h' _ ((tr_verts t _ _).mpr hx)
  have h₂ := h' _ ((tr_verts t _ _).mpr hy)
  have h₃ := h _ (hh u hu)
  have h₄ := h _ (hh v hv)
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at * <;> omega

lemma tr_grid (t x y : T) : ρ (x+t) (y+t) = ρ x y := by
  rw [← grid_sub,add_sub_add_right_eq_sub,grid_sub]

namespace Gas
variable {r L : ℝ} {Λ : Region} {A : SetE} {t : T}

lemma W_translate (ha : verts A ⊆ Λ) (hb : verts (tr t A) ⊆ Λ)
    {X Y : Edge → V} (he : ∀ e ∈ A, X e = Y (front t e)) :
    W Λ r X 0 A = W Λ r Y 0 (tr t A) := by
  obtain ⟨p,hp⟩ := translate_perm (t := t) ha (fun x h => hb ((tr_verts t x _).mpr h))
  let μ := (volume : Measure V).restrict unitCell
  have hh : (volume : Measure (Disp Λ)).restrict (cell Λ) = Measure.pi (fun _ => μ) := by
    rw [cell_pi]; exact Measure.restrict_pi_pi (fun _ => (volume : Measure V)) (fun _ => unitCell)
  let P := MeasurableEquiv.piCongrLeft (fun _ : ↥Λ => V) p
  have hm : MeasurePreserving P (Measure.pi (fun _ => μ)) (Measure.pi (fun _ => μ)) :=
    measurePreserving_piCongrLeft (fun _ => μ) p
  rw [W,W,hh,← hm.integral_comp' (term r Y 0 (tr t A))]
  apply integral_congr_ae
  filter_upwards with z
  have hz (x : T) (hx : x ∈ verts A) : zeroExtend (P z) (x+t) = zeroExtend z x := by
    let i : ↥Λ := ⟨x,ha hx⟩
    have hi : x+t = (p i).val := (hp i hx).symm
    rw [hi,zeroExtend,zeroExtend,dite_eq_left (p i).prop,dite_eq_left (ha hx)]
    exact Equiv.piCongrLeft_apply_apply (fun _ : ↥Λ => V) p z i
  apply prod_equiv (trE t) (fun e => (tr_mem _ _ _).symm)
  intro e h
  change kernel _ _ _ = kernel _ (link (P z) (front t e)+Y _) _
  rw [link,link,tr_head,tr_tail,hz _ (mem_biUnion.mpr ⟨e,h,by simp [endpoints]⟩),
    hz _ (mem_biUnion.mpr ⟨e,h,by simp [endpoints]⟩),he e h]
  rfl

lemma verts_mono {B : SetE} (h : B ⊆ A) : verts B ⊆ verts A :=
  biUnion_subset_biUnion_of_subset_left _ h
lemma tr_mono {B : SetE} (t : T) (h : B ⊆ A) : tr t B ⊆ tr t A :=
  map_subset_map.mpr h

lemma real_translate (h : Thin r L) (ha : verts A ⊆ Λ) (hb : verts (tr t A) ⊆ Λ)
    {X Y : Edge → V} (he : ∀ e ∈ A, X e = Y (front t e)) :
    coefficient (W Λ r X 0) A = coefficient (W Λ r Y 0) (tr t A) := by
  have hm (B D : SetE) : D ∈ B.powerset ↔ tr t D ∈ (tr t B).powerset := by
    rw [mem_powerset,mem_powerset]; exact map_subset_map.symm
  apply sum_equiv (tr t) (hm A)
  intro D hd
  have hs := mem_powerset.mp hd
  have hcard : (tr t A \ tr t D).card = (A \ D).card := by
    simp only [tr,Equiv.finsetCongr_apply,← map_sdiff,card_map]
  rw [hcard,h.real_lg,h.real_lg]
  have hs' : series (W Λ r X 0) D = series (W Λ r Y 0) (tr t D) := by
    apply sum_equiv (tr t) (hm D)
    intro B hB
    have h' := (mem_powerset.mp hB).trans hs
    exact W_translate ((verts_mono h').trans ha) ((verts_mono (tr_mono t h')).trans hb)
      fun e hi => he _ (h' hi)
  rw [hs']

end Gas
end Melting.Fine.Scalar
