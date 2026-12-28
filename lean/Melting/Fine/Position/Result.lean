import Melting.Fine.Position.Compare
import Melting.Fine.Position.Torus

/-! Summing the slip variables in the diagonal comparison and obtaining
the fixed-cost position estimate for all pairs of lattice sites. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Fine
namespace Pos

variable {Λ : Region} {r β w : ℝ} {v : V}

lemma sample_components (p : Sample Λ) (e : ↥(edges Λ)) :
    components Λ ((encoding₀ Λ).val p) e =
      (Upper.vec (p.1 e) + offset p.2 e,0) := by
  have hB : fieldB Λ ((encoding₀ Λ).val p) = sampleB p := by
    have h := coordinates_B (embedSample Λ p)
    rw [sample_embed] at h
    exact h
  have hS : fieldS Λ ((encoding₀ Λ).val p) e = 0 := by
    have h := congrFun (coordinates_S (embedSample Λ p)) e.val
    rw [sample_embed] at h
    change fieldS Λ ((encoding Λ).val (embedSample Λ p)) e = _
    rw [h]; simp
  refine Prod.ext ?_ hS
  change -latticeCoords (fieldB Λ ((encoding₀ Λ).val p) e) = _
  rw [hB]
  have he : (fill Λ 0 p).2 e = p.1 e := by simp [fill,e.prop]
  have ht (x : T) : u (fill Λ 0 p) x = cart (zeroExtend p.2 x) := rfl
  have hn : √(3:ℝ) ≠ 0 := by positivity
  rw [sampleB,B,d,ht,ht,he]
  ext <;> simp [Upper.vec,offset,latticeCoords,lat,cart] <;> field_simp <;> ring

def pairKernel (r : ℝ) (X : V) (m : T) := kernel r X.1 m.1 * kernel r X.2 m.2

lemma weight_product (r : ℝ) (p : Sample Λ) :
    weight r p = ∏ e : ↥(edges Λ), pairKernel r (offset p.2 e) (p.1 e) := by
  rw [weight,gauss,diagonal_eval,Hot.total3,Finset.mul_sum,← sum_neg_distrib,exp_sum]
  apply prod_congr rfl
  intro e _
  rw [sample_components,pairKernel,kernel,kernel,← exp_add]
  congr 1; simp [Hot.sq3,Upper.vec]; ring

lemma pair_int (hr : 0 < r) (hu : r ≤ cutoff) (X : V) :
    (∫ m, pairKernel r X m ∂Measure.count) = base r * (1 + remainder r X) := by
  have hc : (Measure.count : Measure ℤ).prod (Measure.count : Measure ℤ) = Measure.count := by
    apply Measure.ext_of_singleton
    rintro ⟨i,j⟩
    rw [show ({(i,j)} : Set T) = {i} ×ˢ {j} by ext; simp,Measure.prod_prod]
    simp
  unfold pairKernel
  rw [← hc,integral_prod_mul,kernel_int hr,kernel_int hr,factor hr hu]

lemma slip_sum (hr : 0 < r) (hu : r ≤ cutoff) (z : Disp Λ) :
    (∫ m : Slip Λ, weight r (m,z) ∂Measure.count) =
      base r ^ (edges Λ).card * product r z := by
  have hc : (Measure.count : Measure (Slip Λ)) =
      Measure.pi (fun _ : ↥(edges Λ) => (Measure.count : Measure T)) := by
    apply Measure.ext_of_singleton
    intro p; simp [Measure.pi_singleton]
  simp_rw [weight_product]
  rw [hc,integral_fintype_prod_eq_prod (fun i : ↥(edges Λ) => pairKernel r (offset z i))]
  simp_rw [pair_int hr hu]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,product,← prod_attach (edges Λ),
    univ_eq_attach]

lemma diagonal_bound (hr : 0 < r) (hu : r ≤ cutoff) (hv : Wave v) (x y : T)
    (hi : Integrable (weight r) (reference Λ)) :
    (∫ p, weight r p * Orientation.position v x y (fill Λ 0 p) ∂reference Λ) ≤
      upper (rate r) Λ x y * ∫ p, weight r p ∂reference Λ := by
  have hi' : Integrable (fun p : Sample Λ => weight r p * obs v x y p.2) (reference Λ) := by
    refine hi.norm.mono' (hi.aestronglyMeasurable.mul
      ((obs_meas v x y).comp measurable_snd).aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  simp_rw [obs_eq]
  rw [reference,integral_prod_symm _ hi',integral_prod_symm _ hi]
  simp_rw [integral_mul_const,slip_sum hr hu,mul_assoc]
  rw [integral_const_mul,integral_const_mul,mul_left_comm (upper _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (torus_bound hr hu hv) (pow_nonneg (base_pos hr hu).le _)

theorem bound (hw : 0 < w) (hb : 0 < β) (hu : scale w * β ≤ cutoff)
    (hv : Wave v) (Λ : Region) (x y : T) :
    Gv₀ w β v Λ x y ≤ upper (rate (scale w * β)) Λ x y := by
  apply (compare hw hb hv Λ x y).trans
  rw [div_le_iff₀ (weight_pos hw hb)]
  exact diagonal_bound (mul_pos (scale_pos hw) hb) hu hv x y (weight_int hw hb)

end Pos

theorem position : ∀ w : ℝ, 0 < w → ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
    ∀ β : ℝ, 0 < β → β ≤ b → Position w β C c := by
  intro w hw
  have hs := Pos.scale_pos hw
  refine ⟨Pos.cutoff / Pos.scale w,2^12 * 6,π / (8 * Pos.scale w),
    div_pos Pos.cutoff_pos hs,by norm_num,by positivity,?_⟩
  intro β hb hu v hv Λ hΛ x y
  have he : Pos.scale w * β ≤ Pos.cutoff := by rw [mul_comm]; exact (le_div_iff₀ hs).mp hu
  refine ⟨((finiteComparison.2 w hw).2 v hv Λ hΛ x y).1 β hb,
    (Pos.bound hw hb he hv Λ x y).trans_eq ?_⟩
  unfold Pos.upper Pos.rate
  congr 2
  field_simp
  ring

end Melting.Fine
