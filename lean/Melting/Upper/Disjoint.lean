import Melting.Upper.Polymers

/-! Exact factorization for disjoint sets of sites and disjoint lift supports. -/
noncomputable section
open Orientation MeasureTheory Finset
namespace Melting.Upper

def Reads {I A : Type} (s : I → Prop) (f : (I → A) → ℂ) :=
  ∀ x y, (∀ i, s i → x i = y i) → f x = f y

lemma pi_split {I A : Type} [Nonempty A] [Fintype I] [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] (s : I → Prop) [DecidablePred s] (f : (I → A) → ℂ) (g : (I → A) → ℂ)
    (hf : Reads s f) (hg : Reads (fun i => ¬s i) g) :
    (∫ x, f x * g x ∂Measure.pi (fun _ => μ)) =
      (∫ x, f x ∂Measure.pi (fun _ => μ)) * ∫ x, g x ∂Measure.pi (fun _ => μ) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => A) s
  let f' := fun a : (Subtype s → A) => f (fun i => if h : s i then a ⟨i,h⟩ else Classical.arbitrary A)
  let g' := fun b : ({i // ¬s i} → A) => g (fun i => if h : ¬s i then b ⟨i,h⟩ else Classical.arbitrary A)
  have h₁ (x : I → A) : f x = f' (e x).1 := by
    apply hf
    intro i hi
    simp only [dite_eq_left hi]
    rfl
  have h₂ (x : I → A) : g x = g' (e x).2 := by
    apply hg
    intro i hi
    simp only [dite_eq_left hi]
    rfl
  have hm := measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) s
  have ha (u : (Subtype s → A) → ℂ) (v : ({i // ¬s i} → A) → ℂ) :
      (∫ x, u (e x).1 * v (e x).2 ∂Measure.pi (fun _ => μ)) =
      (∫ a, u a ∂Measure.pi (fun _ => μ)) * ∫ b, v b ∂Measure.pi (fun _ => μ) := by
    exact (hm.integral_comp' (fun z => u z.1 * v z.2)).trans (integral_prod_mul _ _)
  have h₃ := ha f' (fun _ => 1)
  have h₄ := ha (fun _ => 1) g'
  simp only [mul_one,one_mul,integral_const,probReal_univ,one_smul] at h₃ h₄
  simp_rw [h₁,h₂]
  rw [ha,h₃,h₄]

variable {Λ : Region}
def readsSite (S : Finset T) (f : Disp Λ → ℂ) := Reads (fun i : ↥Λ => i.val ∈ S) f

lemma site_split {S T' : Finset T} {f g : Disp Λ → ℂ}
    (hd : Disjoint S T') (hf : readsSite S f) (hg : readsSite T' g) :
    (∫ x in cell Λ, f x * g x) = (∫ x in cell Λ, f x) * ∫ x in cell Λ, g x := by
  let μ := (volume : Measure V).restrict unitCell
  let _ : IsProbabilityMeasure μ := by
    have hv : volume unitCell = 1 := by
      change (volume.prod volume) (Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1) = 1
      simp [Measure.prod_prod,Real.volume_Ico]
    constructor; simp [μ,hv]
  have he : (volume : Measure (Disp Λ)).restrict (cell Λ) = Measure.pi (fun _ => μ) := by
    rw [cell_pi]
    exact Measure.restrict_pi_pi (fun _ => (volume : Measure V)) (fun _ => unitCell)
  rw [he]
  refine pi_split (fun i : ↥Λ => i.val ∈ S) f g hf ?_
  intro x y hh
  exact hg x y fun i hi => hh i fun h => disjoint_left.mp hd h hi

lemma supported_reads {S : Finset Edge} {f : Disp Λ → ℂ} (h : SupportedOn S f) :
    readsSite (S.biUnion endpoints) f := by
  intro x y he
  have hz (i : T) (hi : i ∈ S.biUnion endpoints) : zeroExtend x i = zeroExtend y i := by
    unfold zeroExtend
    split
    · exact he _ hi
    · rfl
  exact h x y fun e ha => by
    rw [link,link,hz (head e) (mem_biUnion.mpr ⟨e,ha,by simp [endpoints]⟩),
      hz (tail e) (mem_biUnion.mpr ⟨e,ha,by simp [endpoints]⟩)]

def cut {I A : Type} {S T' : Finset I} (h : S ⊆ T') (x : ↥T' → A) : ↥S → A :=
  fun i => x ⟨i,h i.prop⟩

lemma lift_split {S T' : Finset Edge} (hd : Disjoint S T')
    (f : (↥S → T) → ℂ) (g : (↥T' → T) → ℂ) :
    (∫ x : ↥(S ∪ T') → T, f (cut subset_union_left x) * g (cut subset_union_right x)
      ∂Measure.count) = (∫ x, f x ∂Measure.count) * ∫ y, g y ∂Measure.count := by
  let e : (↥(S ∪ T') → T) ≃ᵐ (↥S → T) × (↥T' → T) := {
    toFun x := (cut subset_union_left x,cut subset_union_right x)
    invFun y := fun i => if h : i.val ∈ S then y.1 ⟨i,h⟩ else
      y.2 ⟨i,(mem_union.mp i.prop).resolve_left h⟩
    left_inv := by
      intro x; funext i; dsimp only; split <;> rfl
    right_inv := by
      intro y
      apply Prod.ext
      · funext i; simp [cut,i.prop]
      · funext i; simp [cut,disjoint_right.mp hd i.prop]
    measurable_toFun := measurable_of_countable _
    measurable_invFun := measurable_of_countable _ }
  have he : MeasurePreserving e Measure.count (Measure.count.prod Measure.count) := by
    refine ⟨e.measurable,Measure.ext_of_singleton fun x => ?_⟩
    rw [Measure.map_apply e.measurable (measurableSet_singleton _)]
    have hp : e ⁻¹' {x} = {e.symm x} := by
      ext y
      exact e.toEquiv.eq_symm_apply.symm
    rw [hp,Measure.count_singleton,show ({x} : Set ((↥S → T) × (↥T' → T))) =
      {x.1} ×ˢ {x.2} by ext; simp [Prod.ext_iff],Measure.prod_prod]
    simp
  exact (he.integral_comp' (fun x => f x.1*g x.2)).trans (integral_prod_mul _ _)

end Melting.Upper
