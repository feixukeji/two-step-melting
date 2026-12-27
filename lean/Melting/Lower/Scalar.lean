import Melting.Lower.Gradient
import Melting.Lower.Characteristic

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open scoped RealInnerProductSpace
variable {Λ : Region} {w β : ℝ}

abbrev asPlane (t : Draw Λ) := (encoding Λ).val t

lemma plane_B (t : Draw Λ) : fieldB Λ (asPlane t) = B (z t).1 := coordinates_B t

lemma plane_S (t : Draw Λ) : fieldS Λ (asPlane t) = fun e => ((z t).2 e:ℝ) := coordinates_S t

def hexS (β : ℝ) (v : EuclideanSpace ℝ (FullIndex Λ)) (i : Slot Λ) :=
  v (.inl i) / √(2*β)

def hexK (v : EuclideanSpace ℝ (FullIndex Λ)) (f : Face) :=
  if h : f ∈ faces Λ then v (.inr ⟨f,h⟩) else 0

lemma hex_norm (hb : 0 < β) (v : EuclideanSpace ℝ (FullIndex Λ)) :
    (∑ i, hexS β v i ^ 2) ≤ ‖v‖^2 / (2*β) ∧
      ∑ f ∈ faces Λ, hexK v f ^ 2 ≤ ‖v‖^2 := by
  have he : ‖v‖^2 = (∑ i : Slot Λ, v (.inl i) ^ 2) + ∑ i : ↥(faces Λ), v (.inr i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  rw [he]
  constructor
  · simp only [hexS,div_pow,sq_sqrt (by positivity : 0 ≤ 2*β),← sum_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [← sum_attach (faces Λ),univ_eq_attach]
    exact le_of_eq (sum_congr rfl fun f _ => by rw [hexK,dite_eq_left f.property]) 

variable [d₀ : Regime]

lemma row_plane (hm : d₀.scalar = true) (_hw : 0 < w) (hb : 0 < β) (t : Draw Λ)
    (i : Slot Λ) : rows Λ β (β*w) (z t) i =
      √(2*β) * fullRows Λ w 1 (asPlane t) (.inl i) := by
  have h₁ : √(2*β) * √(1/2) = √β := by rw [← sqrt_mul (by positivity)]; congr 1; ring
  have h₂ : √(2*β) * √w = √(2*(β*w)) := by rw [← sqrt_mul (by positivity),mul_assoc]
  have he (f) : fieldQ Λ (asPlane t) f = lat (Q (z t) f) := by
    change localQ _ _ f = _
    rw [plane_B,plane_S,localQ_eq]
  rcases i with i|i|i <;>
    simp only [rows,pack,fullRows,Sum.elim_inl,Sum.elim_inr,LinearMap.coe_mk,AddHom.coe_mk,
      WithLp.ofLp_toLp,plane_B,he,included,hm,↓reduceIte,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,← mul_assoc,h₁,h₂]

lemma hex_dot (hm : d₀.scalar = true) (hw : 0 < w) (hb : 0 < β) (t : Draw Λ)
    (v : EuclideanSpace ℝ (FullIndex Λ)) :
    ⟪v,fullRows Λ w 1 (asPlane t)⟫ =
      (∑ i, hexS β v i * rows Λ β (β*w) (z t) i) +
        ∑ f ∈ faces Λ, hexK v f * (c (z t) f:ℝ) := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type,← sum_attach (faces Λ)]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [row_plane hm hw hb,hexS,Real.inner_apply]
    field_simp
  · rw [univ_eq_attach]
    apply sum_congr rfl
    intro f _
    have he : fullRows Λ w 1 (asPlane t) (.inr f) = (c (z t) f:ℝ) := by
      change √1 * curl (fieldS Λ (asPlane t)) f = _
      rw [sqrt_one,one_mul,plane_S,curl_cast]
      rfl
    rw [he,Real.inner_apply,hexK,dite_eq_left f.property,mul_comm]

lemma scalar_obs (hm : d₀.scalar = true) (hw : 0 < w) (hb : 0 < β) (t : Draw Λ)
    (v : EuclideanSpace ℝ (FullIndex Λ)) (ψ : Face → ℝ) :
    observable Λ β (β*w) (hexS β v) 0 (fun f => hexK v f - 2*π*ψ f) (z t) =
    ⟪v,fullRows Λ w 1 (asPlane t)⟫ -
      2*π * ∑ f ∈ faces Λ, ψ f * (c (z t) f:ℝ) := by
  rw [observable,hex_dot hm hw hb,add_comm,add_sub_assoc]
  congr 1
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  simp [field,charge,dot]; ring
end Melting.Lower
