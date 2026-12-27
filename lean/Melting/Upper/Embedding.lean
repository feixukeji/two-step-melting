import Melting.Upper.BlockSupport

/-! Realizations of the dyadic section in the original displacement box.
The insertion at y is trivial on these realizations. -/
noncomputable section
open Orientation Finset Real
namespace Melting.Upper.Block

def backF (x : T) (f : Face) : Face := (f.1-x,f.2)

lemma move_curl (x : T) (X : Edge → V) (f : Face) :
    curl (move x X) f = curl X (backF x f) := by
  obtain ⟨z,c⟩ := f
  cases c <;> simp [curl,move,back,backF,add_sub_right_comm]

lemma back_star (x : T) (e : Edge) : back x e ∈ starEdges 0 ↔ e ∈ starEdges x := by
  rw [star_end,star_end,back_head,back_tail]
  constructor
  · rintro (h|h)
    · exact Or.inl (sub_eq_zero.mp h.symm).symm
    · exact Or.inr (sub_eq_zero.mp h.symm).symm
  · rintro (rfl|rfl) <;> simp

lemma star_eq (x : T) : (starEdges x).image (back x) = starEdges 0 := by
  ext e
  exact ⟨fun h => by obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact (back_star _ _).mpr hi,
    fun h => mem_image.mpr ⟨front x e,(back_star _ _).mp (by simpa),back_front _ _⟩⟩

lemma back_inj (x : T) : Function.Injective (back x) :=
  Function.LeftInverse.injective (back_front_left x)
where
  back_front_left (x) : Function.LeftInverse (front x) (back x) := front_back x

variable {m n d : ℕ} {Λ : Region} {x y : T} {δ : ℝ} (e : Leaves d ≃ Fin (n+1))

def embedding (Λ : Region) (x : T) (m : ℕ) (e : Leaves d ≃ Fin (n+1)) :
    Data (hex m) n →ₗ[ℝ] BondArray Λ where
  toFun X i := move x (sectionField (hex m) e X) i
  map_add' _ _ := by funext i; simp [move]
  map_smul' _ _ := by funext i; simp [move]

lemma encoded (hd : Valid δ) (hb : Bulk δ Λ x y) (hm : 10 ≤ m)
    (hs : m = side (2^d) δ (radius x y)) (X : Data (hex m) n) :
    extendB Λ (embedding Λ x m e X) = move x (sectionField _ e X) := by
  funext j
  rw [extendB_apply]
  split
  · rfl
  next hj => exact Eq.symm (by_contra fun h => hj ((section_inside e X hd hb hm hs j h).1))

lemma realize (hd : Valid δ) (hb : Bulk δ Λ x y) (hm : 10 ≤ m)
    (hs : m = side (2^d) δ (radius x y)) (p : Points (hex m) n) :
    ∃ z : Sample Λ, sampleB z = move x (sectionField _ e (coordinates _ _ p)) := by
  apply realize_box hb.1
  · exact fun j hj => by_contra fun h => hj (section_inside e _ hd hb hm hs j h).1
  · intro f
    rw [move_curl]
    exact section_integral e _ _

lemma realization_bonds {p : Points (hex m) n} {z : Sample Λ}
    (hz : sampleB z = move x (sectionField _ e (coordinates _ _ p))) :
    bondsAt Λ z = embedding Λ x m e (coordinates _ _ p) := by
  funext j
  rw [bondsAt_apply,hz]; rfl

lemma realization_spin {p : Points (hex m) n} {z : Sample Λ}
    (hz : sampleB z = move x (sectionField _ e (coordinates _ _ p))) :
    omega x (fill Λ 0 z) = ((2:ℝ)^d)⁻¹ * omega 0 (fill (hex m) 0 p.1) := by
  let g := fun i => dot (J (dir i)) (sampleB p.1 i)
  have he (i : Edge) (hi : i ∈ starEdges x) :
      dot (J (dir i)) (sampleB z i) = ((2:ℝ)^d)⁻¹ * g (back x i) := by
    rw [hz,move,section_star _ _ _ ((back_star _ _).mpr hi)]
    change dot _ (_ • extendB _ (bondsAt _ p.1) _) = _
    rw [extendB_bonds]
    simp [g,back_dir,dot]; ring
  change (∑ i ∈ starEdges x, dot (J (dir i)) (sampleB z i)) / 6 =
    ((2:ℝ)^d)⁻¹ * ((∑ j ∈ starEdges 0, g j)/6)
  rw [sum_congr rfl he,← mul_sum,← sum_image (back_inj x).injOn,star_eq,mul_div_assoc]

lemma exterior_u (z : Sample Λ) {i : T} (hi : i ∉ Λ) : u (fill Λ 0 z) i = 0 := by
  simp [u,fill,hi,cart]

lemma position_origin {p : Points (hex m) n} {z : Sample Λ}
    (hz : sampleB z = move x (sectionField _ e (coordinates _ _ p))) :
    reduce (u (fill Λ 0 z) x) = reduce (u (fill (hex m) 0 p.1) 0) := by
  let Y := sectionField _ e (coordinates _ _ p)
  let v := fun i => reduce (u (fill Λ 0 z) (i+x))
  have h : East Y v := by
    have hv (i : Edge) : reduce (sampleB z (front x i)) =
        reduce (u (fill Λ 0 z) (head (front x i))) -
        reduce (u (fill Λ 0 z) (tail (front x i))) := sample_potential _ _
    rw [hz] at hv
    constructor
    · intro j
      simpa [move,front,back,head,tail,v,Y,add_right_comm j x a] using hv (j,0)
    · intro j
      simpa [move,front,back,head,tail,v,Y,add_right_comm j x b] using hv (j,1)
  have h' := subdivision_potential (X := extendB _ (bondsAt _ p.1))
    (Q := allocation _ e (coordinates _ _ p)) h
  rw [extendB_bonds] at h'
  let f := fun i : T => (2^d:ℕ) • i + x
  have hf : Function.Injective f := by
    intro i j hij
    have he : (2^d:ℕ) • i = (2^d:ℕ) • j := add_right_cancel hij
    simpa [Prod.ext_iff,nsmul_eq_mul] using he
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := (Set.infinite_range_of_injective hf).exists_notMem_finset
    (Λ ∪ (hex m).image f)
  have hi' : i ∉ hex m := fun h => hi (mem_union_right _ (mem_image_of_mem _ h))
  have hi'' : f i ∉ Λ := fun h => hi (mem_union_left _ h)
  have hu := h'.unique (sample_potential (fill (hex m) 0 p.1)).east i
  have h₁ : v ((2^d:ℕ) • i) = 0 := by
    change reduce (u (fill Λ 0 z) (f i)) = _
    rw [exterior_u _ hi'',map_zero]
  rw [h₁,exterior_u _ hi',map_zero,sub_zero,smul_zero] at hu
  have hh := sub_eq_zero.mp hu.symm
  simpa [v] using hh

end Melting.Upper.Block
