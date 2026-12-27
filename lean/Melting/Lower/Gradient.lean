import Melting.FullRows
import Melting.Path
import Melting.Lower.Airy

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open scoped RealInnerProductSpace
variable {Λ : Region} {l : Edge →₀ ℤ} {x y : T} {w : ℝ}

def gradRow (Λ : Region) (e : Edge) : Plane Λ →ₗ[ℝ] ℝ where
  toFun z := g (fieldB Λ z) (fieldS Λ z) e
  map_add' z u := by
    change rotationRow Λ (head e) (z+u) - rotationRow Λ (tail e) (z+u) -
      √3 * fieldS Λ (z+u) e = _
    rw [map_add,map_add,map_add]
    simp only [Pi.add_apply,rotationRow,LinearMap.coe_mk,AddHom.coe_mk,g]
    ring
  map_smul' t z := by
    change rotationRow Λ (head e) (t • z) - rotationRow Λ (tail e) (t • z) -
      √3 * fieldS Λ (t • z) e = _
    rw [map_smul,map_smul,map_smul]
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,rotationRow,LinearMap.coe_mk,AddHom.coe_mk,g]
    ring

def projRow (Λ : Region) (l : Edge →₀ ℤ) (D : Finset Edge) :=
  p • ∑ e ∈ D, (projection l e) • gradRow Λ e

def gradCost (w : ℝ) := p^2 * 128 * 518400 / min (1/2) w
lemma gradCost_pos (hw : 0 < w) : 0 < gradCost w := by unfold gradCost p; positivity

lemma projRow_eval (z : Plane Λ) (l : Edge →₀ ℤ) (D : Finset Edge) :
    projRow Λ l D z = p * ∑ e ∈ D, projection l e * g (fieldB Λ z) (fieldS Λ z) e := by
  simp [projRow,LinearMap.sum_apply,gradRow]

theorem projection_source (Λ : Region) (hw : 0 < w) (hl : Routes x y l) (D : Finset Edge) :
    ∃ v : EuclideanSpace ℝ (FullIndex Λ), ‖v‖^2 ≤ gradCost w * log (2 + radius x y) ∧
      ∀ z : Plane Λ, p * (∑ e ∈ D, projection l e * g (fieldB Λ z) (fieldS Λ z) e) =
        ⟪v,fullRows Λ w 1 z⟫ := by
  have hp : 0 ≤ log (2+radius x y) :=
    log_nonneg (by linarith [show 0 ≤ radius x y from sqrt_nonneg _])
  simp_rw [← projRow_eval]
  apply dual_row (fullRows Λ w 1) (projRow Λ l D) (mul_nonneg (gradCost_pos hw).le hp)
  intro z
  let X := fieldB Λ z
  let s := fieldS Λ z
  have hx (e) (he : e ∉ edges Λ) : X e = 0 := by simp [X,fieldB,he]
  have hs (e) (he : e ∉ edges Λ) : s e = 0 := by
    have hf : e ∉ free Λ := fun h => he (mem_filter.mp h).1
    simp [s,fieldS,hf]
  have hc := gradient_estimate hx hs D
  have hq : min (1/2) w * total Λ X s ≤ ‖fullRows Λ w 1 z‖^2 := by
    rw [full_norm hw one_pos]
    change _ ≤ action Λ w 1 X s
    rw [total,action,mul_add,mul_add]
    have h₁ := min_le_left ((1:ℝ)/2) w
    apply add_le_add
    · apply add_le_add
      · exact (mul_le_mul_of_nonneg_right h₁ (sum_nonneg (s := edges Λ) (fun e _ => sq_nonneg (P X e)))).trans_eq (by ring)
      · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sum_nonneg fun _ _ => sq_nonneg' _)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [projRow_eval,mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg p))
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ((partial_sq (projection l) D).trans (projection_bound hl)) hc
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (sq_nonneg p))
  apply le_trans _ (mul_le_mul_of_nonneg_left hq (mul_nonneg (gradCost_pos hw).le hp))
  unfold gradCost
  have hh : 0 < min (1/2) w := by positivity
  exact le_of_eq (by field_simp)

def zone (Λ : Region) := Λ ∪ ((edges Λ).image tail ∪ (edges Λ).image head)

lemma edges_zone (Λ : Region) : edges Λ ⊆ edges (zone Λ) :=
  biUnion_subset_biUnion_of_subset_left _ subset_union_left

lemma quiet_g {X : Edge → V} {s : Edge → ℝ} (hx : ∀ e, e ∉ edges Λ → X e = 0)
    (hs : ∀ e, e ∉ edges Λ → s e = 0) (e) (he : e ∉ edges (zone Λ)) : g X s e = 0 := by
  have ha (x) (h : x ∉ zone Λ) : angle X s x = 0 := by
    have ht (i) (hi : i ∈ starEdges x) : i ∉ edges Λ := by
      intro h'
      apply h
      apply mem_union_right
      rcases (star_end _ _).mp hi with ha|ha
      · exact mem_union_left _ (mem_image.mpr ⟨i,h',ha.symm⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨i,h',ha.symm⟩)
    rw [angle,sum_eq_zero (fun i hi => by
      simp [endpoint,hx i (ht i hi),hs i (ht i hi),dot]),zero_div]
  have hh := hs e (fun h => he (edges_zone _ h))
  rw [edge_mem_iff,not_or] at he
  simp [g,ha _ he.1,ha _ he.2,hh]

theorem angular_path {X : Edge → V} {s : Edge → ℤ}
    (hx : ∀ e, e ∉ edges Λ → X e = 0) (hs : ∀ e, e ∉ edges Λ → s e = 0)
    (hl : Routes x y l) {ψ : Face → ℝ} (hψ : ∀ e, (l e:ℝ) - projection l e = dualScalar ψ e) :
    let σ := fun e => (s e:ℝ)
    cos (p * (angle X σ x - angle X σ y)) =
      cos (p * (∑ e ∈ edges (zone Λ), projection l e * g X σ e) -
        2*π * ∑ f ∈ faces Λ, ψ f * ((curl s f:ℤ):ℝ)) := by
  intro σ
  let D := edges (zone Λ)
  have hout := quiet_g hx (s := σ) (fun e he => by simp [σ,hs e he])
  have h₁ : ∑ e ∈ l.support, (l e:ℝ) * g X σ e = ∑ e ∈ D, (l e:ℝ) * g X σ e := by
    apply Eq.trans (b := ∑ e ∈ l.support ∪ D, (l e:ℝ)*g X σ e)
    · exact sum_subset subset_union_left fun e _ he => by simp [Finsupp.notMem_support_iff.mp he]
    · exact (sum_subset subset_union_right fun e _ he => by simp [hout e he]).symm
  have h₂ : (∑ e ∈ D, dualScalar ψ e * g X σ e) =
      -√3 * ∑ f ∈ faces Λ, ψ f * ((curl s f:ℤ):ℝ) := by
    rw [← adj_scalar _ _ hout]
    simp only [curl_g,σ,curl_cast]
    rw [← sum_subset (show faces Λ ⊆ faces (zone Λ) from
      biUnion_subset_biUnion_of_subset_left _ subset_union_left) (fun f _ hn => by
        simp [inactive_curl _ hs f hn]),mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h₃ : ∑ e ∈ D, (l e:ℝ) * g X σ e =
      (∑ e ∈ D, projection l e * g X σ e) + -√3 * ∑ f ∈ faces Λ, ψ f * ((curl s f:ℤ):ℝ) := by
    rw [← h₂,← sum_add_distrib]
    exact sum_congr rfl fun e _ => by rw [← hψ]; ring
  have h₄ := hl (angle X σ)
  unfold Finsupp.sum at h₄
  let n := ∑ e ∈ l.support, l e * s e
  have he : angle X σ x - angle X σ y = (∑ e ∈ D, (l e:ℝ) * g X σ e) + √3*n := by
    rw [← h₄,← h₁]
    unfold n
    rw [Int.cast_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun e _ => by simp [g,σ]; ring
  have h₅ : p*√3 = 2*π := div_mul_cancel₀ _ (by positivity)
  rw [he,h₃,show ∀ A B : ℝ, p * (A + -√3*B + √3*n) =
      p*A - 2*π*B + n*(2*π) by intros; rw [← h₅]; ring,cos_add_int_mul_two_pi]
end Melting.Lower
