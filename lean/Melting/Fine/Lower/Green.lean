import Melting.Fine.Lower.Parseval
import Melting.Fine.Lower.Integral
import Mathlib.Algebra.QuadraticDiscriminant

/-! The sharp free-field Green bound, first for each transverse edge
component and then for its six-term star average. -/
noncomputable section
open Orientation Orientation.Infinite Real MeasureTheory Finset
namespace Melting.Fine.Lower

variable {Λ : Region} {X : Edge → V} {w β : ℝ}

lemma test_bound (hw : 0 < w) (Λ : Region) (X : Edge → V) (i : Fin 3) (x y : T)
    {k : V} (hk : k ∈ bz) :
    test (sites Λ) (tangent X i) x y k ^ 2 ≤
      envelope (lead w) (loss w) x y k * (freq Λ X k).energy k w := by
  have h := envelope_ge (lead_nonneg w) (loss_nonneg w) x y k
  have hn := (freq Λ X k).energy_nn k hw
  rcases (Q_nonneg k).eq_or_lt with he|hp
  · have hh : 0 ≤ envelope (lead w) (loss w) x y k :=
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans h
    have ht : chi k x = chi k y := by simp [Q_zero he.symm,chi,dot]
    rw [test,ht,sub_self,norm_zero,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hh hn
  apply le_trans _ (mul_le_mul_of_nonneg_right h hn)
  rw [test,mul_pow,osc,mul_assoc,← tangent_hat]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [mul_pow,sq_sqrt hn] using
    pow_le_pow_left₀ (norm_nonneg _) ((freq Λ X k).bound k hw hk hp i) 2

lemma young {t c e : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (ht : t^2 ≤ c*e) (s : ℝ) :
    2*s*t ≤ c + s^2*e := by
  have h : s*t ≤ √c * (|s| * √e) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,sq_abs,sq_sqrt hc,sq_sqrt he]
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg s)]
  have h' := sq_nonneg (√c - |s| * √e)
  rw [sub_sq,mul_pow,sq_abs,sq_sqrt he,sq_sqrt hc] at h'
  linarith only [h,h']

lemma integrated (h : Supported Λ X) (hw : 0 < w) (hb : 0 < β) (i : Fin 3) (x y : T) :
    (∫ k in bz, test (sites Λ) (tangent X i) x y k)^2 ≤
      (mass / β * ‖elasticRows Λ w β X‖^2) *
        (∫ k in bz, envelope (lead w) (loss w) x y k) := by
  let f := test (sites Λ) (tangent X i) x y
  let g := envelope (lead w) (loss w) x y
  let e := fun k => (freq Λ X k).energy k w
  have hf : IntegrableOn f bz := test_int _ _ _ _
  have hg : IntegrableOn g bz := envelope_int _ _ _ _
  have he : IntegrableOn e bz := (energy_parseval h hw hb).1
  have hd : discrim (∫ k in bz, e k) (-2*(∫ k in bz, f k)) (∫ k in bz, g k) ≤ 0 := by
    apply discrim_le_zero
    intro s
    have hh : (∫ k in bz, 2*s*f k) ≤ ∫ k in bz, g k + s^2*e k := by
      apply integral_mono_ae (hf.const_mul _) (hg.fun_add (he.const_mul _))
      filter_upwards [ae_restrict_mem
        (show MeasurableSet bz from measurableSet_Ico.prod measurableSet_Ico)] with k hk
      have h₀ : 0 ≤ g k := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans
        (envelope_ge (lead_nonneg w) (loss_nonneg w) x y k)
      exact young ((freq Λ X k).energy_nn k hw) h₀ (test_bound hw Λ X i x y hk) s
    rw [integral_const_mul,integral_add hg (he.const_mul _),integral_const_mul] at hh
    linarith only [hh]
  rw [← (energy_parseval h hw hb).2]
  unfold discrim at hd
  change (∫ k in bz, f k)^2 ≤ (∫ k in bz, e k) * (∫ k in bz, g k)
  linarith only [hd]

def M (w β R : ℝ) :=
  (cost (lead w) (loss w) + (lead w)^2 * (4*π/area) * log (2 + R)) / (mass * β)

lemma M_nonneg (w : ℝ) (hb : 0 < β) (x y : T) : 0 ≤ M w β (radius x y) := by
  have ha := area_pos
  have hm := mass_pos
  have hl : 0 ≤ log (2+radius x y) := log_nonneg (by linarith [show 0 ≤ radius x y from sqrt_nonneg _])
  unfold M cost
  positivity

theorem tangent_bound (h : Supported Λ X) (hw : 0 < w) (hb : 0 < β) (i : Fin 3) (x y : T) :
    (tangent X i x - tangent X i y)^2 ≤
      M w β (radius x y) * ‖elasticRows Λ w β X‖^2 := by
  have hm := mass_pos
  have hh := pow_le_pow_left₀ (mul_nonneg hm.le (abs_nonneg _))
    (diff_bound (h.tangent i) x y) 2
  rw [mul_pow,sq_abs] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  apply (hh.trans (integrated h hw hb i x y)).trans
  apply (mul_le_mul_of_nonneg_left (envelope_bound (lead w) (loss w) x y)
    (by positivity : 0 ≤ mass / β * ‖elasticRows Λ w β X‖^2)).trans_eq
  unfold M
  field_simp

lemma spin_eq (X : Edge → V) (x : T) :
    spin x X = (∑ e ∈ starEdges 0, tangent X e.2 (x+e.1)) / 6 := by
  let move := fun e : Edge => (x+e.1,e.2)
  have hm : Function.Injective move := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    simpa [move] using h
  have he : starEdges x = (starEdges 0).image move := by simp [move,starEdges,sub_eq_add_neg]
  rw [spin_apply,he,sum_image hm.injOn]
  rfl

theorem spin_bound (h : Supported Λ X) (hw : 0 < w) (hb : 0 < β) (x y : T) :
    (spin x X - spin y X)^2 ≤ M w β (radius x y) * ‖elasticRows Λ w β X‖^2 := by
  let K := M w β (radius x y) * ‖elasticRows Λ w β X‖^2
  have hn : 0 ≤ K := mul_nonneg (M_nonneg w hb x y) (sq_nonneg _)
  have ht (e : Edge) (_ : e ∈ starEdges 0) :
      |tangent X e.2 (x+e.1) - tangent X e.2 (y+e.1)| ≤ √K := by
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    have he : radius (x+e.1) (y+e.1) = radius x y := by simp [radius]
    have hh := tangent_bound h hw hb e.2 (x+e.1) (y+e.1)
    rwa [he] at hh
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum ht)
  rw [sum_const,star_size,nsmul_eq_mul,Nat.cast_ofNat] at hh
  have hs : |spin x X - spin y X| ≤ √K := by
    rw [spin_eq,spin_eq,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by norm_num : (0:ℝ)<6),
      div_le_iff₀ (by norm_num)]
    linarith only [hh]
  simpa only [sq_abs,sq_sqrt hn] using pow_le_pow_left₀ (abs_nonneg _) hs 2

end Melting.Fine.Lower
