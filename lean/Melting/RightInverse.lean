import Melting.Spokes

noncomputable section
open Orientation
namespace Melting.Hot

variable (Λ : Region)


theorem single_lift (f : ↥(faces Λ)) :
    ∃ x ∈ Λ, f.val ∈ starFaces x ∧ ∃ L : T →+ Field,
      ∀ y, On x (L y) ∧ qmap (L y) = atom f.val y := by
  obtain ⟨x,hx,hf⟩ := Finset.mem_biUnion.mp f.property
  obtain ⟨A,hA,ha⟩ := local_inverse x a f hf
  obtain ⟨B,hB,hb⟩ := local_inverse x b f hf
  let L : T →+ Field := {
    toFun := fun y => y.1 • A + y.2 • B
    map_zero' := by simp
    map_add' := by intros; simp [add_smul]; abel }
  refine ⟨x,hx,hf,L,fun y => ⟨(hA.mul y.1).add (hB.mul y.2),?_⟩⟩
  change qmap (y.1 • A + y.2 • B) = _
  rw [map_add,map_zsmul,map_zsmul,ha,hb]
  funext g
  by_cases hg : g = f.val
  · subst g
    ext <;> simp [atom,a,b]
  · simp [atom,hg]

abbrev Charges (Λ : Region) := ↥(faces Λ) → T

def qBox : Field →+ Charges Λ where
  toFun z f := qmap z f
  map_zero' := by funext f; simp
  map_add' := by intros; funext f; simp [map_add]

def Active (z : Field) := ∀ e, e ∉ edges Λ → z.1 e = 0 ∧ z.2 e = 0

theorem right_inverse :
    ∃ L : Charges Λ →+ Field, (∀ y, Active Λ (L y)) ∧
      (∀ y, qBox Λ (L y) = y) ∧
      ∀ y e, (∀ x ∈ Λ, e ∈ starEdges x → ∀ f : ↥(faces Λ), f.val ∈ starFaces x → y f = 0) →
        (L y).1 e = 0 ∧ (L y).2 e = 0 := by
  choose x hx using single_lift Λ
  have hf (f) := (hx f).2.1
  choose L hL using fun f => (hx f).2.2
  let S : Charges Λ →+ Field := {
    toFun y := ∑ f, L f (y f)
    map_zero' := by simp
    map_add' := by intros; simp [map_add,Finset.sum_add_distrib] }
  have loc (y : Charges Λ) (e : Edge)
      (h : ∀ x ∈ Λ, e ∈ starEdges x → ∀ f : ↥(faces Λ), f.val ∈ starFaces x → y f = 0) :
      (S y).1 e = 0 ∧ (S y).2 e = 0 := by
    have he (f) : (L f (y f)).1 e = 0 ∧ (L f (y f)).2 e = 0 := by
      by_cases hi : e ∈ starEdges (x f)
      · rw [h _ (hx f).1 hi f (hf f),map_zero]; simp
      · exact (hL f _).1 e hi
    change (∑ f, L f (y f)).1 e = 0 ∧ (∑ f, L f (y f)).2 e = 0
    simp only [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]
    exact ⟨Finset.sum_eq_zero fun f _ => (he f).1,Finset.sum_eq_zero fun f _ => (he f).2⟩
  refine ⟨S,fun y e he => loc y e (fun i hi hm => False.elim
    (he (Finset.mem_biUnion.mpr ⟨i,hi,hm⟩))),?_,loc⟩
  intro y
  funext g
  change qmap (∑ f, L f (y f)) g.val = y g
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single g]
  · rw [(hL g _).2]; simp [atom]
  · intro f _ hn
    have h : g.val ≠ f.val := fun hg => hn (Subtype.ext hg.symm)
    rw [(hL f _).2]; simp [atom,h]
  · simp

def project (L : Charges Λ →+ Field) (z : Field) := z - L (qBox Λ z)

theorem splitting (L : Charges Λ →+ Field) (h : ∀ y, qBox Λ (L y) = y) :
    ∃ e : Field ≃+ (qBox Λ).ker × Charges Λ,
      ∀ z, (e z).1.val = project Λ L z ∧ (e z).2 = qBox Λ z := by
  let e : Field ≃+ (qBox Λ).ker × Charges Λ := {
    toFun z := (⟨project Λ L z,by simp [project,h,AddMonoidHom.mem_ker]⟩,qBox Λ z)
    invFun z := z.1.val + L z.2
    left_inv := by intro z; simp [project]
    right_inv := by
      rintro ⟨⟨z,hz⟩,y⟩
      change qBox Λ z = 0 at hz
      apply Prod.ext
      · apply Subtype.ext; simp [project,h,hz]
      · simp [h,hz]
    map_add' := by
      intro z w
      apply Prod.ext
      · apply Subtype.ext; simp [project]; abel
      · simp }
  exact ⟨e,fun _ => ⟨rfl,rfl⟩⟩

end Melting.Hot
