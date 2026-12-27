import Melting.Upper.Refine

/-! Allocate the prescribed curls among the leaves of every active
coarse face. Inactive faces carry zero. -/
noncomputable section
open Orientation Finset
namespace Melting.Upper.Block

variable {Λ : Region} {n d : ℕ} (e : Leaves d ≃ Fin (n+1))

def allocation (Λ : Region) (e : Leaves d ≃ Fin (n+1)) : Data Λ n →ₗ[ℝ] Charges d where
  toFun X f j := if h : f ∈ faces Λ then subcharge Λ n ⟨f,h⟩ (e j) X else 0
  map_add' X Y := by funext f j; split <;> simp [*]
  map_smul' a X := by funext f j; split <;> simp [*]

lemma inactive (X : BondArray Λ) (a : Edge) (ha : a ∉ edges Λ) : extendB Λ X a = 0 :=
  by simp [extendB_apply,ha]

lemma allocate (X : Data Λ n) : realizes (extendB Λ X.1) (allocation Λ e X) := by
  intro f
  by_cases h : f ∈ faces Λ
  · simp only [allocation,LinearMap.coe_mk,AddHom.coe_mk,h,↓reduceDIte]
    exact (e.sum_comp fun j => subcharge Λ n ⟨f,h⟩ j X).trans (subcharge_sum X _)
  · simp [allocation,h,inactive_curl _ (inactive X.1) f h]

lemma lat_extra (p : Points Λ n) (f : ↥(faces Λ)) (i : Fin (n+1)) :
    ∃ z, subcharge Λ n f i (coordinates Λ n p) = lat z := by
  refine Fin.cases ?_ (fun i => ?_) i
  · refine ⟨totalCharge p.1 f - ∑ j, p.2 f j,?_⟩
    simp [subcharge,curlRow,extraEntry,coordinates,LinearMap.sum_apply,
      extendB_bonds,lat_sub,lat_sum,totalCharge_eq]
  · exact ⟨p.2 f i,by simp [subcharge,coordinates,extraEntry]⟩

def sectionField (Λ : Region) (e : Leaves d ≃ Fin (n+1)) : Data Λ n →ₗ[ℝ] Edge → V where
  toFun X := subdivide d (extendB Λ X.1) (allocation Λ e X)
  map_add' X Y := by simp only [Prod.fst_add,map_add,subdivision_add]
  map_smul' r X := by simp only [Prod.smul_fst,map_smul,subdivision_smul,RingHom.id_apply]

lemma section_integral (p : Points Λ n) :
    IntegralCurls (sectionField Λ e (coordinates Λ n p)) := by
  apply subdivision_integral (allocate e _)
  intro f i
  by_cases h : f ∈ faces Λ
  · simpa [allocation,h] using lat_extra p ⟨f,h⟩ (e i)
  · exact ⟨0,by simp [allocation,h]⟩

lemma elastic_limit (X : BondArray Λ) :
    Limited (fun j => P (extendB Λ X) j ^2) (elasticSq Λ X) := by
  intro S
  rw [elastic_eval]
  apply le_trans (b := ∑ i ∈ S ∩ edges Λ, P (extendB Λ X) i^2)
  · apply le_of_eq
    symm
    apply sum_subset inter_subset_left
    intro i hi h
    have hn : i ∉ edges Λ := fun ha => h (mem_inter.mpr ⟨hi,ha⟩)
    simp [P,inactive X i hn,dot]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _

lemma charge_limit (X : Data Λ n) : Limited (mass (allocation Λ e X)) (chargeCost Λ n X) := by
  have he : chargeCost Λ n X = ∑ f ∈ faces Λ, mass (allocation Λ e X) f := by
    rw [charge_eval,sum_subtype (faces Λ) (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro f _
    simp only [mass,allocation,LinearMap.coe_mk,AddHom.coe_mk,f.prop,↓reduceDIte]
    exact (e.sum_comp fun i => Orientation.sq (subcharge Λ n f i X)).symm
  intro S
  rw [he]
  apply le_trans (b := ∑ f ∈ S ∩ faces Λ, mass (allocation Λ e X) f)
  · apply le_of_eq
    symm
    apply sum_subset inter_subset_left
    intro i hi h
    have hn : i ∉ faces Λ := fun ha => h (mem_inter.mpr ⟨hi,ha⟩)
    simp [mass,allocation,hn]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ =>
    sum_nonneg fun _ _ => sq_nonneg' _

theorem section_cost (X : Data Λ n) :
    Limited (fun j => P (sectionField Λ e X) j ^ 2)
      (price d * (elasticSq Λ X.1 + chargeCost Λ n X)) ∧
    Limited (fun f => Orientation.sq (curl (sectionField Λ e X) f))
      (chargeCost Λ n X) :=
  subdivision_cost (allocate e X) (elastic_limit X.1) (charge_limit e X)

lemma section_star (X : Data Λ n) (i : Edge) (hi : i ∈ starEdges 0) :
    sectionField Λ e X i = ((2:ℝ)^d)⁻¹ • extendB Λ X.1 i :=
  subdivision_star _ _ _ i hi

end Melting.Upper.Block
