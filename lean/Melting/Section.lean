import Melting.Model

noncomputable section
open Orientation MeasureTheory Real
namespace Melting

variable {Λ : Region} {M : Type} [AddCommGroup M]

/-- Extend an equality on the east-pointing forest backwards from the exterior. -/
lemma forest_unique (v : T → M) (hv : ∀ x, x ∉ Λ → v x = 0)
    (ht : ∀ x ∈ Λ, v (x+a) = v x) : v = 0 := by
  classical
  funext x
  by_contra h
  let S := Λ.filter fun i => v i ≠ 0
  have hs (i : T) (hi : v i ≠ 0) : i ∈ S :=
    Finset.mem_filter.mpr ⟨by_contra fun hh => hi (hv _ hh),hi⟩
  obtain ⟨y,hy,hm⟩ := Finset.exists_max_image S Prod.fst ⟨x,hs x h⟩
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hy
  have := hm _ (hs (y+a) (by rwa [ht y h₁]))
  simp [a] at this

/-- The exterior of an integer rectangle is connected via horizontal and vertical edges. -/
lemma exterior_constant (hΛ : IsBox Λ) (v : T → M)
    (hv : ∀ e, e ∉ edges Λ → v (head e) = v (tail e)) :
    ∃ t, ∀ x, x ∉ Λ → v x = t := by
  obtain ⟨l,r,d,u,h⟩ := hΛ.2
  have row (j : ℤ) (hj : ¬(d ≤ j ∧ j ≤ u)) (i k : ℤ) : v (i,j) = v (k,j) := by
    have step (m : ℤ) : v (m+1,j) = v (m,j) := by
      simpa [head,tail,a] using hv ((m,j),0) (by
        simp [edge_mem_iff,head,tail,a,h]; omega)
    exact (constant_int (fun m => v (m,j)) step i).trans
      (constant_int (fun m => v (m,j)) step k).symm
  have col (i : ℤ) (hi : ¬(l ≤ i ∧ i ≤ r)) (j k : ℤ) : v (i,j) = v (i,k) := by
    have step (m : ℤ) : v (i,m+1) = v (i,m) := by
      simpa [head,tail,b] using hv ((i,m),1) (by
        simp [edge_mem_iff,head,tail,b,h]; omega)
    exact (constant_int (fun m => v (i,m)) step j).trans
      (constant_int (fun m => v (i,m)) step k).symm
  refine ⟨v (l-1,d-1),?_⟩
  rintro ⟨i,j⟩ hx
  rw [h] at hx
  by_cases hi : l ≤ i ∧ i ≤ r
  · exact (row j (by omega) i _).trans (col _ (by omega) _ _)
  · exact (col i hi j _).trans (row _ (by omega) _ _)

lemma closed_on_section (hΛ : IsBox Λ) (s : Edge → M)
    (hs : ∀ e, e ∉ free Λ → s e = 0)
    (hc : ∀ f ∈ faces Λ, curl s f = 0) : s = 0 := by
  have hi (e) (he : e ∉ edges Λ) := hs e (by simp [free,he])
  obtain ⟨v,_,hv⟩ := closed_potential s (fun f => by
    by_cases hf : f ∈ faces Λ
    · exact hc f hf
    · exact inactive_curl s hi f hf)
  obtain ⟨t,ht⟩ := exterior_constant hΛ v (fun e he =>
    sub_eq_zero.mp ((hv e).symm.trans (hi e he)))
  have h := forest_unique (Λ := Λ) (fun x => v x - t)
    (fun x hx => sub_eq_zero.mpr (ht x hx)) (fun x hx => by
      have hh := (hv (x,0)).symm.trans (hs _ (by simp [free,hx]))
      have he : v (x+a) = v x := by simpa [head,tail,sub_eq_zero] using hh
      rw [he])
  have ht' (x) : v x = t := sub_eq_zero.mp (congrFun h x)
  funext e
  rw [hv,ht',ht',sub_self]; rfl

/-- The unique angular gauge on a box, with arbitrary exterior lifts fixed. -/
theorem tree_section (hΛ : IsBox Λ) (s : Edge → M) :
    ∃! n : T → M, (∀ x, x ∉ Λ → n x = 0) ∧
      ∀ x ∈ Λ, s (x,0) + (n (x+a) - n x) = 0 := by
  obtain ⟨l,r,d,u,h⟩ := hΛ.2
  let n := fun x : T => if x ∈ Λ then
    ∑ k ∈ Finset.range (r+1-x.1).toNat, s ((x.1+k,x.2),0) else 0
  have hn (x) (hx : x ∉ Λ) : n x = 0 := by simp [n,hx]
  have ht (x) (hx : x ∈ Λ) : s (x,0) + (n (x+a) - n x) = 0 := by
    obtain ⟨i,j⟩ := x
    have hh := (h i j).mp hx
    have he : (r+1-i).toNat = (r-i).toNat + 1 := by omega
    simp only [n, hx, ↓reduceIte,a,Prod.mk_add_mk,add_zero,he,
      Finset.sum_range_succ',Nat.cast_zero, Nat.cast_add,Nat.cast_one]
    split
    · have eq (k : ℕ) : i + ((k:ℤ)+1) = i+1+k := by omega
      simp only [show r+1-(i+1) = r-i by omega,eq]
      abel
    next hne =>
      rw [h] at hne
      simp [show (r-i).toNat = 0 by omega]
  refine ⟨n,⟨hn,ht⟩,?_⟩
  rintro m ⟨hm,hs⟩
  apply sub_eq_zero.mp
  apply forest_unique (Λ := Λ)
  · intro x hx; simp [hm x hx,hn x hx]
  · intro x hx
    simp only [Pi.sub_apply]
    have hh := add_left_cancel ((hs x hx).trans (ht x hx).symm)
    rw [sub_eq_iff_eq_add.mp hh]
    abel

end Melting
