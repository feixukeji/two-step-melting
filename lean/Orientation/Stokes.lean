import Orientation.Geometry

/-! Global finite sums. An incidence identity handles both the curl adjoint
and the cancellation of the area term in the Korn estimate. -/
noncomputable section
open Function
namespace Orientation

section
variable {M : Type} [AddCommGroup M]

def incidence (L R : Edge → M) (f : Face) :=
  let x := f.1
  if f.2 then L (x,0) + L (x,2) - R (x,1)
  else L (x+a,1) - R (x+b,0) - R (x,2)

private lemma splitSum {ι : Type} [Fintype ι] (g : T × ι → M) (hg : HasFiniteSupport g) :
    ∑ᶠ p, g p = ∑ᶠ x : T, ∑ i, g (x,i) := by
  classical
  let S := (hg.image Prod.fst).toFinset
  have hm (x : T) (i : ι) (hi : g (x,i) ≠ 0) : x ∈ S :=
    ((hg.image Prod.fst).mem_toFinset).mpr ⟨(x,i),hi,rfl⟩
  have h₁ : support g ⊆ ↑(S ×ˢ (Finset.univ : Finset ι)) :=
    fun ⟨x,i⟩ h => Finset.mem_product.mpr ⟨hm x i h,Finset.mem_univ _⟩
  have h₂ : support (fun x => ∑ i, g (x,i)) ⊆ ↑S := by
    intro x h
    by_contra hn
    exact h (Finset.sum_eq_zero fun i _ => by_contra fun hi => hn (hm x i hi))
  rw [finsum_eq_sum_of_support_subset _ h₁, finsum_eq_sum_of_support_subset _ h₂,
    Finset.sum_product]

private lemma rowFinite {g : Edge → M} (hg : HasFiniteSupport g) (i : Fin 3) (z : T) :
    HasFiniteSupport (fun x => g (x+z,i)) := by
  apply HasFiniteSupport.comp_of_injective (f := g) (g := fun x => (x+z,i)) _ hg
  intro x y h
  simpa using h

private lemma rows {g : Edge → M} (hg : HasFiniteSupport g) (i : Fin 3) :
    HasFiniteSupport (fun x => g (x,i)) := by simpa using rowFinite hg i 0

lemma finite_incidence {L R : Edge → M} (hl : HasFiniteSupport L) (hr : HasFiniteSupport R) :
    HasFiniteSupport (incidence L R) := by
  have hu := ((rows hl 0).add (rows hl 2)).sub (rows hr 1)
  have hd := ((rowFinite hl 1 a).sub (rowFinite hr 0 b)).sub (rows hr 2)
  refine ((hu.image (fun x => (x,true))).union
    (hd.image (fun x => (x,false)))).subset ?_
  rintro ⟨x,c⟩ h
  cases c
  · exact Or.inr ⟨x,h,rfl⟩
  · exact Or.inl ⟨x,h,rfl⟩

lemma sum_incidence {L R : Edge → M} (hl : HasFiniteSupport L) (hr : HasFiniteSupport R) :
    ∑ᶠ f, incidence L R f = ∑ᶠ e, (L e - R e) := by
  have hu := ((rows hl 0).add (rows hl 2)).sub (rows hr 1)
  have hd := ((rowFinite hl 1 a).sub (rowFinite hr 0 b)).sub (rows hr 2)
  have shift (g : Edge → M) (z : T) (i : Fin 3) :
      ∑ᶠ x, g (x+z,i) = ∑ᶠ x, g (x,i) :=
    finsum_comp_equiv (Equiv.addRight z) (f := fun x => g (x,i))
  rw [splitSum _ (finite_incidence hl hr),finsum_sub_distrib hl hr,splitSum _ hl,splitSum _ hr]
  simp only [Fintype.sum_bool,incidence,Fin.sum_univ_three, Bool.false_eq_true, ↓reduceIte]
  erw [finsum_add_distrib hu hd, finsum_sub_distrib ((rows hl 0).add (rows hl 2)) (rows hr 1),
    finsum_add_distrib (rows hl 0) (rows hl 2),
    finsum_sub_distrib ((rowFinite hl 1 a).sub (rowFinite hr 0 b)) (rows hr 2),
    finsum_sub_distrib (rowFinite hl 1 a) (rowFinite hr 0 b),
    finsum_add_distrib ((rows hl 0).add (rows hl 1)) (rows hl 2),
    finsum_add_distrib ((rows hr 0).add (rows hr 1)) (rows hr 2),
    finsum_add_distrib (rows hl 0) (rows hl 1),finsum_add_distrib (rows hr 0) (rows hr 1),
    shift L a 1,shift R b 0]
  abel

theorem sum_curl {X : Edge → M} (hx : HasFiniteSupport X) : ∑ᶠ f, curl X f = 0 := by
  simpa using (show ∑ᶠ f, curl X f = ∑ᶠ e, (X e - X e) from sum_incidence hx hx)

end

def leftFace (e : Edge) : Face :=
  if e.2 = 1 then (e.1-a,false) else (e.1,true)
def rightFace (e : Edge) : Face :=
  if e.2 = 0 then (e.1-b,false) else if e.2 = 1 then (e.1,true) else (e.1,false)

theorem adjoint (h : Face → V) {X : Edge → V} (hx : HasFiniteSupport X) :
    ∑ᶠ f, dot (h f) (curl X f) = ∑ᶠ e, dot (dual h e) (X e) := by
  let L := fun e => dot (h (leftFace e)) (X e)
  let R := fun e => dot (h (rightFace e)) (X e)
  have hs (F : Edge → Face) : HasFiniteSupport (fun e => dot (h (F e)) (X e)) := by
    apply Set.Finite.subset hx
    intro e he
    exact fun hz => he (by simp [hz,dot])
  calc
    _ = ∑ᶠ f, incidence L R f := by
      apply finsum_congr
      rintro ⟨x,c⟩
      cases c <;> simp [incidence,curl,L,R,leftFace,rightFace,dot] <;> ring
    _ = ∑ᶠ e, (L e - R e) := sum_incidence (hs leftFace) (hs rightFace)
    _ = _ := by
      apply finsum_congr
      rintro ⟨x,k⟩
      fin_cases k <;> simp [dual,L,R,leftFace,rightFace,dot] <;> ring

end Orientation
