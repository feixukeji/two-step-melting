import Melting.Global
import Melting.Gaussian
import Orientation.Green

noncomputable section
open Orientation Real
namespace Melting

abbrev ElasticIndex (Λ : Region) := ↥(edges Λ) ⊕ (↥(faces Λ) ⊕ ↥(faces Λ))

def elasticRows (Λ : Region) (w β : ℝ) :
    (Edge → V) →ₗ[ℝ] EuclideanSpace ℝ (ElasticIndex Λ) where
  toFun X := WithLp.toLp 2 (Sum.elim (fun e => √(β/2) * P X e)
    (Sum.elim (fun f => √(β*w) * (curl X f).1) (fun f => √(β*w) * (curl X f).2)))
  map_add' X Y := by
    have hc (f) : curl (X+Y) f = curl X f + curl Y f := by
      simp only [curl,Pi.add_apply]; split <;> abel
    ext i
    rcases i with i|i|i <;> simp [P,dot,hc] <;> ring
  map_smul' t X := by
    have hc (f) : curl (t • X) f = t • curl X f := by
      simp only [curl,Pi.smul_apply]; split <;> simp [smul_add,smul_sub]
    ext i
    rcases i with i|i|i <;> simp [P,dot,hc] <;> ring

lemma elastic_norm (Λ : Region) {w β : ℝ} (hw : 0 < w) (hb : 0 < β) (X : Edge → V) :
    ‖elasticRows Λ w β X‖^2 =
      β/2 * (∑ e ∈ edges Λ, P X e ^ 2) +
      β*w * ∑ f ∈ faces Λ, Orientation.sq (curl X f) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [elasticRows,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,
    Sum.elim_inl,Sum.elim_inr,mul_pow,sq_sqrt (by positivity : 0 ≤ β/2),
    sq_sqrt (by positivity : 0 ≤ β*w)]
  rw [← Finset.sum_add_distrib]
  rw [← Finset.sum_attach (edges Λ),← Finset.sum_attach (faces Λ)]
  simp only [Finset.univ_eq_attach,Finset.mul_sum,
    Orientation.sq,dot,pow_two,mul_add]

def spin (x : T) : (Edge → V) →ₗ[ℝ] ℝ where
  toFun X := angle X 0 x
  map_add' X Y := by
    simp [angle,endpoint,dot,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' r X := by
    simp [angle,endpoint,dot]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intros; ring

lemma spin_apply (x : T) (X : Edge → V) :
    spin x X = (∑ e ∈ starEdges x, dot (J (dir e)) (X e)) / 6 := by
  simp [spin,angle,endpoint]

lemma spin_variation (Λ : Region) (X : Edge → V) (hx : ∀ e, e ∉ edges Λ → X e = 0)
    (x y : T) : (spin x X - spin y X)^2 ≤ 128 * log (2 + radius x y) *
      (518400 * quad Λ X) := by
  let S := (edges Λ).image tail ∪ (edges Λ).image head
  let u := fun z => spin z X
  have hu (z) (hz : z ∉ S) : u z = 0 := by
    unfold u; rw [spin_apply]
    have h (e) (he : e ∈ starEdges z) : X e = 0 := by
      apply hx; intro h
      apply hz
      rcases (star_end z e).mp he with h'|h'
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,h,h'.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,h,h'.symm⟩)
    rw [Finset.sum_eq_zero (fun e he => by simp [h e he,dot]),zero_div]
  have hv (e) (he : e ∉ edges S) : bondCost u e = 0 := by
    rw [edge_mem_iff,not_or] at he
    simp [bondCost,hu _ he.1,hu _ he.2]
  apply le_trans (green u (edges S) hv x y)
  have hr : 0 ≤ radius x y := sqrt_nonneg _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
  have hg := gradient_estimate hx (s := 0) (fun _ _ => rfl) (edges S)
  have hc (f) : curl (0 : Edge → ℝ) f = 0 := by simp [curl]
  have hq (f) : localQ X 0 f = -curl X f := by simp [localQ,hc]
  simpa [totalCost,bondCost,g,u,spin,total,hq,hc,quad,Orientation.sq,dot] using hg

end Melting
