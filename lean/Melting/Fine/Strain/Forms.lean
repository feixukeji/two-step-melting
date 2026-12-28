import Melting.Fine.Strain.Compare
import Melting.Fine.Strain.Geometry

/-! The additional real coordinate is the imposed strain. The second
quadratic form is diagonal in lattice coordinates on the shifted bonds.
This leaves a scalar cost proportional to the boundary circulation. -/
noncomputable section
open Orientation Real MeasureTheory Finset
open Melting.Upper.Block
namespace Melting.Fine.Strain

abbrev Aug (Λ : Region) := BondArray Λ × ℝ
def inject (Λ : Region) : Sample Λ →+ Aug Λ where
  toFun z := (bondsAt Λ z,0)
  map_zero' := by simp
  map_add' _ _ := by simp

def load (Λ : Region) (F : Orientation.Strain) (s : ℝ) : Aug Λ := (s • U Λ F,s)
lemma load_zero (Λ : Region) (F : Orientation.Strain) : load Λ F 0 = 0 := by
  simp [load]

def unshift (Λ : Region) (F : Orientation.Strain) : Aug Λ →ₗ[ℝ] BondArray Λ where
  toFun x := x.1 - x.2 • U Λ F
  map_add' x y := by simp [add_smul]; abel
  map_smul' t x := by simp [smul_sub,mul_smul]

def source (Λ : Region) (F : Orientation.Strain) (w β : ℝ) : QuadraticForm ℝ (Aug Λ) :=
  (β/2) • (elasticSq Λ).comp (LinearMap.fst ℝ _ _) +
    (β*w) • (curlSq Λ).comp (unshift Λ F)

def rate (w β : ℝ) := β * (1+24*w)
def fee (Λ : Region) (F : Orientation.Strain) (w β : ℝ) :=
  2*β*w*boundary Λ F
def target (Λ : Region) (F : Orientation.Strain) (w β : ℝ) : QuadraticForm ℝ (Aug Λ) :=
  rate w β • (∑ e : ↥(edges Λ), vSq.comp (coords.comp
    ((LinearMap.proj e).comp (LinearMap.fst ℝ _ _)))) +
  fee Λ F w β • QuadraticMap.linMulLin (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)

variable {Λ : Region} {w β : ℝ}

lemma source_eval (F : Orientation.Strain) (w β : ℝ) (x : Aug Λ) :
    source Λ F w β x = β/2 * elasticSq Λ x.1 +
      β*w * curlSq Λ (x.1 - x.2 • U Λ F) := by simp [source,unshift]

lemma target_eval (F : Orientation.Strain) (w β : ℝ) (x : Aug Λ) :
    target Λ F w β x = rate w β * (∑ e, size (coords (x.1 e))) + fee Λ F w β*x.2^2 := by
  simp [target,vSq_eval,size,Orientation.sq,dot,pow_two]

lemma inject_meas (Λ : Region) : Measurable (inject Λ) := by
  have h : Measurable (bondsAt Λ) := Measurable.of_eval fun i =>
    (cont_sampleB Λ i).measurable
  exact h.prodMk measurable_const

lemma inject_zero (Λ : Region) (m) (hm : m ∈ (Orientation.gauge Λ).range) :
    inject Λ m = 0 := by
  have h : bondsAt Λ m = 0 := congrArg Prod.fst ((encoding₀ Λ).vanishes m hm)
  exact Prod.ext h rfl

lemma rate_pos (hw : 0 < w) (hb : 0 < β) : 0 < rate w β := by unfold rate; positivity

lemma fee_nonneg (Λ : Region) (F : Orientation.Strain) (hw : 0 < w) (hb : 0 < β) :
    0 ≤ fee Λ F w β := mul_nonneg (by positivity) (boundary_nonneg _ _)

lemma coord_cost (x : V) : Orientation.sq x ≤ 2*size (coords x) := by
  have he : cart (coords x) = x := cart_latticeCoords x
  conv_lhs => rw [← he]
  generalize coords x = y
  simp only [Orientation.sq,dot,cart,size]
  have ht := congrArg (fun t => t*y.2^2) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  linarith only [ht,sq_nonneg (y.1-y.2),sq_nonneg y.1,sq_nonneg y.2]

lemma curl_sub (X Y : BondArray Λ) (s : ℝ) :
    curlSq Λ (X - s • Y) ≤ 2 * curlSq Λ X + 2 * curlSq Λ Y * s^2 := by
  rw [curl_eval,curl_eval,curl_eval,mul_sum,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro f _
  have he : curl (extendB Λ (X-s • Y)) f =
      curl (extendB Λ X) f - s • curl (extendB Λ Y) f :=
    show curlRow Λ f (X-s • Y) = curlRow Λ f X - s • curlRow Λ f Y by rw [map_sub,map_smul]
  rw [he]
  have hh := sq_nonneg' (curl (extendB Λ X) f + s • curl (extendB Λ Y) f)
  simp only [Orientation.sq,dot,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh ⊢
  linarith only [hh]

lemma comparison (hw : 0 < w) (hb : 0 < β) (F : Orientation.Strain) (x : Aug Λ) :
    source Λ F w β x ≤ target Λ F w β x := by
  rw [source_eval,target_eval]
  let X := extendB Λ x.1
  let D := ∑ e ∈ edges Λ, Orientation.sq (X e)
  have he : elasticSq Λ x.1 ≤ D := by
    rw [elastic_eval]
    apply sum_le_sum
    intro e _
    change P X e^2 ≤ Orientation.sq (X e)
    have hd := dir_unit e
    simp [P,Orientation.sq,dot,J] at hd ⊢
    linarith only [congrArg (fun z => z*((X e).1^2+(X e).2^2)) hd,
      sq_nonneg ((dir e).1*(X e).2-(dir e).2*(X e).1)]
  have hc : curlSq Λ x.1 ≤ 6*D := by
    rw [curl_eval]
    exact Hot.curl_boundV (fun e he => by simp [extendB_apply,he])
  have hd : D ≤ 2 * ∑ e, size (coords (x.1 e)) := by
    unfold D
    rw [← sum_attach (edges Λ),mul_sum,univ_eq_attach]
    apply sum_le_sum
    intro e _
    simp only [X,extendB_apply,e.property,↓reduceDIte]
    exact coord_cost _
  have hh := curl_sub x.1 (U Λ F) x.2
  unfold rate fee boundary
  linarith only [mul_le_mul_of_nonneg_left he hb.le,
    mul_le_mul_of_nonneg_left hc (mul_pos hb hw).le,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ β * (1+24*w) by positivity),
    mul_le_mul_of_nonneg_left hh (mul_pos hb hw).le]

end Melting.Fine.Strain
