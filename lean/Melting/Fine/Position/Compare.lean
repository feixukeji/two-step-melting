import Melting.StatementFine
import Melting.Finite
import Melting.HotCost
import Melting.Raise
import Orientation.Rotation

/-! Dominate the elastic and curl energies by a diagonal sum of squares
in lattice coordinates. The auxiliary turn coordinate vanishes identically
on the original samples. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Fine.Pos

variable {Λ : Region} {w β r : ℝ} {v : V}

def scale (w : ℝ) := (1+96*w+12*1) / π

lemma scale_pos (hw : 0 < w) : 0 < scale w := by unfold scale; positivity

def original (Λ : Region) (w β : ℝ) : QuadraticForm ℝ (Plane Λ) :=
  β • ∑ i : FullIndex Λ,
    let L := (EuclideanSpace.proj i).toLinearMap.comp (fullRows Λ w 1)
    QuadraticMap.linMulLin L L

lemma original_eval (w β : ℝ) (z : Plane Λ) :
    original Λ w β z = β * ‖fullRows Λ w 1 z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [original,pow_two,mul_add]

lemma original_weight (Λ : Region) (w β : ℝ) :
    gauss (fun p => original Λ w β ((encoding₀ Λ).val p)) = gauss (rawQ₀ Λ w 1 β) := by
  funext p; rw [gauss,original_eval]; rfl

def components (Λ : Region) : Plane Λ →ₗ[ℝ] Hot.Bonds Λ where
  toFun z e := (-latticeCoords (fieldB Λ z e),fieldS Λ z e)
  map_add' z t := by ext <;> simp [latticeCoords] <;> ring
  map_smul' a z := by ext <;> simp [latticeCoords] <;> ring

def diagonal (Λ : Region) (r : ℝ) := (Hot.diagForm Λ r).comp (components Λ)
def weight (r : ℝ) : Sample Λ → ℝ := gauss fun p => diagonal Λ r ((encoding₀ Λ).val p)

lemma diagonal_eval (r : ℝ) (z : Plane Λ) :
    diagonal Λ r z = π*r*Hot.total3 (components Λ z) := Hot.diag_eval r _

lemma cart_bound (X : V) : Orientation.sq (cart X) ≤ 2 * (X.1^2 + X.2^2) := by
  simp only [cart,Orientation.sq,dot]
  linarith only [congrArg (fun a => a * X.2^2) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3)),
    sq_nonneg (X.1-X.2),sq_nonneg X.1,sq_nonneg X.2]

lemma components_bound (z : Plane Λ) :
    (∑ e ∈ edges Λ, Orientation.sq (fieldB Λ z e)) +
      (∑ e ∈ edges Λ, fieldS Λ z e ^ 2) ≤ 2 * Hot.total3 (components Λ z) := by
  rw [← sum_add_distrib,← sum_attach (edges Λ),Hot.total3,univ_eq_attach,mul_sum]
  apply sum_le_sum
  intro e _
  have hh := cart_bound (latticeCoords (fieldB Λ z e))
  rw [cart_latticeCoords] at hh
  simp only [Hot.sq3,components,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_neg,Prod.snd_neg,neg_sq]
  linarith only [hh,sq_nonneg (fieldS Λ z e)]

lemma dominates (hw : 0 < w) (hb : 0 < β) (z : Plane Λ) :
    original Λ w β z ≤ diagonal Λ (scale w * β) z := by
  have hx : ∀ e, e ∉ edges Λ → fieldB Λ z e = 0 := fun e he => by simp [fieldB,he]
  have hs : ∀ e, e ∉ edges Λ → fieldS Λ z e = 0 := by
    intro e he
    have hn : e ∉ free Λ := fun h => he (mem_filter.mp h).1
    simp [fieldS,hn]
  have hh := Hot.hotcomp hx hs hb hw one_pos 0
  rw [lift_action] at hh
  rw [original_eval,full_norm hw one_pos,diagonal_eval]
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (components_bound z) (by positivity :
    0 ≤ β * (1+96*w+12*1) / 2)).trans_eq
  unfold scale
  field_simp

lemma readable (Λ : Region) : Readable (Orientation.gauge Λ).range (encoding₀ Λ).val :=
  ⟨(encoding₀ Λ).vanishes,(encoding₀ Λ).meas⟩

lemma weight_int (hw : 0 < w) (hb : 0 < β) :
    Integrable (weight (Λ := Λ) (scale w * β)) (reference Λ) := by
  have hn (z : Plane Λ) : 0 ≤ diagonal Λ (scale w * β) z := by
    apply le_trans _ (dominates hw hb z)
    rw [original_eval]
    positivity
  obtain ⟨L,hl,he⟩ := as_squares _ (readable Λ) _ hn
  have hm : Measurable (fun p => diagonal Λ (scale w * β) ((encoding₀ Λ).val p)) := by
    simp_rw [he]; exact hl.measurable _
  have hi := zero_int Λ hw one_pos hb
  rw [← original_weight] at hi
  apply hi.mono' hm.neg.exp.aestronglyMeasurable
  filter_upwards with p
  rw [gauss,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
  exact neg_le_neg (dominates hw hb _)

lemma weight_pos (hw : 0 < w) (hb : 0 < β) :
    0 < ∫ p, weight (scale w * β) p ∂reference Λ := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
    (weight_int hw hb)).mpr
  simp [Function.support,exp_ne_zero,NeZero.ne (reference Λ)]

theorem compare (hw : 0 < w) (hb : 0 < β) (hv : Wave v) (Λ : Region) (x y : T) :
    Gv₀ w β v Λ x y ≤
      (∫ p, weight (scale w * β) p * Orientation.position v x y (fill Λ 0 p) ∂reference Λ) /
      ∫ p, weight (scale w * β) p ∂reference Λ := by
  obtain ⟨F,hF⟩ := position_eq (Λ := Λ) x y hv.1
  have hi := zero_int Λ hw one_pos hb
  have hz := gauss_pos ((encoding₀ Λ).law (fullRows Λ w 1) hi)
  have h := quadratic_comparison (reference_law Λ) ((encoding₀ Λ).character F)
    _ (readable Λ) (original Λ w β) (diagonal Λ (scale w * β))
    (fun z => by rw [original_eval]; positivity) (dominates hw hb)
    (by rwa [original_weight])
  unfold Improves wave at h
  rw [original_weight] at h
  simp_rw [position_zero hF] at h
  rw [Gv₀,← zero_eq hw one_pos hb F _ (position_zero hF),zeroMean,mean]
  simp_rw [position_zero hF]
  rw [div_le_div_iff₀ hz (weight_pos hw hb),mul_comm _ (∫ p, gauss (rawQ₀ Λ w 1 β) p ∂reference Λ)]
  exact h

end Melting.Fine.Pos
