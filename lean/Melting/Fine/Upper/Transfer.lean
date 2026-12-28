import Melting.Fine.Upper.Raise

/-! Transfer the scalar current bound to the observable in the statement. -/
noncomputable section
open Orientation Real MeasureTheory
open Melting.Upper.Block
namespace Melting.Fine.Upper

variable {Λ : Region} {w β r a : ℝ} {U F : Edge → V}

lemma integral_zero (Λ : Region) (r a : ℝ) (U : Edge → V) :
    integral Λ r a U 0 = ∫ z, density r a U z ∂joint Λ := by
  simp [integral,arg,test,dot]

lemma joint_nonzero (Λ : Region) : NeZero (joint Λ) := by
  constructor; intro h
  have he : joint Λ (({0} ×ˢ Set.univ) ×ˢ Set.Ico 0 1) = 1 := by
    rw [joint,Measure.prod_prod,slice_mass]; simp [Real.volume_Ico]
  simp [h] at he

lemma integral_pos (h : Dominates Λ w β r a U) (hw : 0 < w) (hb : 0 < β) :
    0 < integral Λ r a U 0 := by
  rw [integral_zero]
  apply (integral_pos_iff_support_of_nonneg (f := density r a U)
    (fun _ => mul_nonneg (exp_nonneg _) (exp_nonneg _)) (h.int hw hb)).mpr
  simp [Function.support,density,mass,exp_ne_zero,(joint_nonzero Λ).out]

lemma comparison (hw : 0 < w) (hb : 0 < β) (h : Dominates Λ w β r a U)
    (F : Edge → V) :
    (∫ z, Orientation.density Λ (quadratic w) β 0 0 0 z * cos (test F (bondsAt Λ z))
      ∂reference Λ) / Orientation.mass Λ (quadratic w) β 0 0 0 ≤
      integral Λ r a U F / integral Λ r a U 0 := by
  let : NeZero (joint Λ) := joint_nonzero Λ
  obtain ⟨f,hf,he⟩ := sourceChar Λ F
  have H := quadratic_comparison (joint_law Λ) hf (emb Λ) (readable Λ)
    (old Λ w β) (new Λ r a U) (old_nn hw hb) h (orig_int hw hb Λ)
  let D := Orientation.density Λ (quadratic w) β 0 0 0
  let Z := ∫ t : ℝ, exp (-(1:ℝ)*t^2)
  have hz : 0 < Z := by unfold Z; rw [integral_gaussian]; positivity
  have hp := admissible_quadratic hw
  rw [div_le_div_iff₀ (mass_pos Λ 0 0 0 hp hb (vacuum_allowed hp)) (integral_pos h hw hb)]
  apply le_of_mul_le_mul_right _ hz
  rw [integral_zero,integral,Orientation.mass]
  unfold Improves wave at H
  simp only [he,raised_eq,original_eq hw hb] at H
  have h₁ : (∫ x, D x.1 * exp (-(1:ℝ)*x.2^2) * cos (arg F x) ∂joint Λ) =
      (∫ z, D z * cos (test F (bondsAt Λ z)) ∂reference Λ) * Z := by
    simp only [arg,mul_right_comm (D _) (exp _)]
    exact integral_prod_mul (μ := reference Λ) (ν := volume)
      (fun z => D z * cos (test F (bondsAt Λ z))) (fun t : ℝ => exp (-(1:ℝ)*t^2))
  have h₂ : (∫ x, D x.1 * exp (-(1:ℝ)*x.2^2) ∂joint Λ) =
      (∫ z, D z ∂reference Λ) * Z := integral_prod_mul (μ := reference Λ) (ν := volume)
        D (fun t : ℝ => exp (-(1:ℝ)*t^2))
  dsimp [D,joint] at h₁ h₂
  rw [h₁,h₂] at H
  unfold joint
  linarith only [H]

lemma bound (hw : 0 < w) (hb : 0 < β) (h : Dominates Λ w β r a U)
    (hr : 0 < r) (hp : 9 ≤ π/r) (hu : activity (π/r) ≤ 1/131072)
    (ha : 1 ≤ a) {g : Edge → ℝ} (hl : Local Λ (2*gain Λ F U-2*a) U g) :
    (∫ z, Orientation.density Λ (quadratic w) β 0 0 0 z * cos (test F (bondsAt Λ z))
      ∂reference Λ) / Orientation.mass Λ (quadratic w) β 0 0 0 ≤
      2 * exp (π/r*normSq (edges Λ) F + 2*charge Λ (π/r) g + a - gain Λ F U) := by
  have hr' : r ≤ π := by linarith [(le_div_iff₀ hr).mp hp]
  have ha' := zero_lt_one.trans_le ha
  refine (comparison hw hb h F).trans ((div_le_iff₀ (integral_pos h hw hb)).mpr ?_)
  have he := estimate hp hu ha hl (series_bounds hr hr' ha' F (h.slice hw hb))
  rw [integral_eq hr hr' ha' (h.int hw hb),integral_eq hr hr' ha' (h.int hw hb),
    show gain Λ 0 U = 0 by simp [gain,dot],mul_left_comm (2*exp _)]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg (factor_pos Λ hr).le
    (integral_nonneg fun _ => exp_nonneg _))

end Melting.Fine.Upper
