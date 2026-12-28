import Melting.Fine.Lower.Heat
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Uniformly integrable errors and the sharp logarithmic term. -/
noncomputable section
open Orientation Orientation.Infinite Real MeasureTheory
namespace Melting.Fine.Lower

def pole (k : V) := 1 / √(Q k)

lemma pole_int : IntegrableOn pole bz := by
  let _ : Measure.IsAddHaarMeasure volume (G := V) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hd : Module.finrank ℝ V = 2 := by simp [V,Module.finrank_prod]
  have h : LocallyIntegrable pole volume := by
    have hm : Measurable pole := by unfold pole Q; fun_prop
    apply locallyIntegrable_of_norm_le_rpow (C := 2) (α := 1) (by rw [hd]; decide)
      (by rw [hd]; norm_num) _ hm.aestronglyMeasurable
    filter_upwards with k
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold pole; positivity : 0 ≤ pole k),
      Real.rpow_neg (norm_nonneg _),Real.rpow_one,← div_eq_mul_inv]
    by_cases hk : k = 0
    · simp [hk,pole,Q]
    have hp : 0 < Q k := (Q_nonneg k).lt_of_ne (fun he => hk (Q_zero he.symm))
    rw [pole,div_le_div_iff₀ (by positivity) (norm_pos_iff.mpr hk),one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,sq_sqrt hp.le,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases le_total |k.1| |k.2| with h|h
    · rw [max_eq_right h,sq_abs]
      linarith [Q_lower k,sq_nonneg k.1,sq_nonneg k.2]
    · rw [max_eq_left h,sq_abs]
      linarith [Q_lower k,sq_nonneg k.1,sq_nonneg k.2]
  exact (h.integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

def time (x y : T) := (2 + radius x y)^2

lemma time_ge (x y : T) : 1 ≤ time x y := by
  have hn : 0 ≤ radius x y := sqrt_nonneg _
  unfold time; nlinarith

lemma time_pos (x y : T) : 0 < time x y := zero_lt_one.trans_le (time_ge _ _)

def main (x y : T) (k : V) :=
  4 + band x y (time x y) k + (16 * time x y) * heat (time x y) k

lemma main_int (x y : T) : IntegrableOn (main x y) bz :=
  ((integrable_const _).add (band_int x y _)).add
    ((heat_int (time_pos x y)).integrableOn.const_mul _)

lemma main_ge (x y : T) (k : V) :
    osc x y k / Q k ≤ main x y k := by
  have ht := time_pos x y
  have h₀ : 0 ≤ osc x y k := sq_nonneg _
  have hs : 0 ≤ heat (time x y) k := exp_nonneg _
  rcases (Q_nonneg k).eq_or_lt with h|h
  · have hb : 0 ≤ band x y (time x y) k :=
      integral_nonneg fun _ => mul_nonneg (exp_nonneg _) h₀
    rw [← h,div_zero,main]
    positivity
  have hh : 1 - heat 1 k ≤ Q k := by
    rw [heat]; linarith [add_one_le_exp (-1*Q k)]
  have hi : (1 - heat 1 k) * osc x y k ≤ 4 * Q k := by
    apply (mul_le_mul_of_nonneg_right hh h₀).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (osc_le _ _ _) h.le
  have he := mul_le_mul_of_nonneg_left (osc_small x y k) hs
  rw [main,band_eq x y (time_ge _ _) h]
  field_simp
  unfold time at *
  linarith only [hi,he]

def fixed := (∫ _ : V in bz, (4:ℝ)) + 16*π/area

lemma main_bound (x y : T) :
    (∫ k in bz, main x y k) ≤ fixed + 4*π/area * log (2 + radius x y) := by
  have ht := time_pos x y
  have hi := heat_int ht
  have hh := setIntegral_le_integral (s := bz) hi (.of_forall fun _ => exp_nonneg _)
  rw [heat_mass ht] at hh
  have he : 16*time x y * (∫ k in bz, heat (time x y) k) ≤ 16*π/area :=
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 16*time x y)).trans_eq
      (by field_simp)
  have hb := band_bound x y (time_ge x y)
  rw [show log (time x y) = 2 * log (2+radius x y) by rw [time,log_pow]; norm_num] at hb
  unfold main
  rw [integral_add ((integrable_const (4:ℝ)).fun_add (band_int x y (time x y)))
    (hi.integrableOn.const_mul _),integral_add (integrable_const _) (band_int x y _),
    integral_const_mul,fixed]
  simp only [div_eq_mul_inv] at he hb ⊢
  linarith only [he,hb]

def rest (A B : ℝ) (k : V) := 8*A*B*pole k + 4*B^2
def envelope (A B : ℝ) (x y : T) (k : V) := A^2 * main x y k + rest A B k
def cost (A B : ℝ) := |A^2 * fixed + ∫ k in bz, rest A B k|

lemma rest_int (A B : ℝ) : IntegrableOn (rest A B) bz :=
  (pole_int.const_mul _).add (integrable_const _)

lemma envelope_int (A B : ℝ) (x y : T) : IntegrableOn (envelope A B x y) bz :=
  ((main_int _ _).const_mul _).add (rest_int _ _)

lemma envelope_ge {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (x y : T) (k : V) :
    osc x y k * (A / √(Q k) + B)^2 ≤ envelope A B x y k := by
  have h := mul_le_mul_of_nonneg_left (main_ge x y k) (sq_nonneg A)
  have hp : 0 ≤ pole k := by unfold pole; positivity
  have hh := mul_le_mul_of_nonneg_right (osc_le x y k)
    (show 0 ≤ 2*A*B*pole k + B^2 by positivity)
  rw [add_sq,div_pow,sq_sqrt (Q_nonneg k),envelope,rest]
  simp only [pole,div_eq_mul_inv] at h hh ⊢
  linarith only [h,hh]

lemma envelope_bound (A B : ℝ) (x y : T) :
    (∫ k in bz, envelope A B x y k) ≤
      cost A B + A^2 * (4*π/area) * log (2 + radius x y) := by
  unfold envelope cost
  rw [integral_add ((main_int x y).const_mul _) (rest_int _ _),integral_const_mul]
  linarith only [le_abs_self (A^2 * fixed + ∫ k in bz, rest A B k),
    mul_le_mul_of_nonneg_left (main_bound x y) (sq_nonneg A)]

end Melting.Fine.Lower
