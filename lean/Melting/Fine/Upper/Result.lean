import Melting.Fine.Upper.Large

/-! Upper bound on the sixth angular correlation with an exponentially
small relative error in its logarithmic exponent. -/
noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Fine
namespace Upper

lemma trivial_bound {w β : ℝ} (hw : 0 < w) (hb : 0 < β) (Λ : Region) (x y : T) :
    Gα₀ w β 6 Λ x y ≤ 1 := by
  have ha := admissible_quadratic hw
  have hi := integrable_density Λ 0 0 0 ha hb
  have hf := ((Controlled.rotation (Λ := Λ) x).sub (Controlled.rotation y)).cosine ha hb 6
  unfold Gα₀ gibbs resample
  apply (div_le_one (mass_pos Λ 0 0 0 ha hb (vacuum_allowed ha))).mpr
  exact integral_mono hf hi fun z => mul_le_of_le_one_right
    (density_nonneg Λ 0 0 0 _ _ z) (cos_le_one _)

theorem upper {w β ε : ℝ} (hw : 0 < w) (hb : 0 < β) (he : HotEnough w β ε) :
    SixUpper w β ε := by
  obtain ⟨θ,ht,ht',hθ⟩ := margin he.pos
  intro δ hd
  obtain ⟨S,_,hS⟩ := eventually_ready hd (amplitude_pos hw hb) ht ht'
  let K := 2*exp (fixed w β)
  let B := exp (S*eta₀ w β)
  refine ⟨max K B,lt_of_lt_of_le (exp_pos _) (le_max_right _ _),?_⟩
  intro Λ x y h
  have hr : 1 ≤ radius x y := h.2.1
  have hp : 0 < 2 + radius x y := by linarith
  by_cases hl : S ≤ level x y
  · obtain ⟨a,b,hab⟩ := hS x y hr hl
    exact (large hw hb he hd hθ h hab).trans (mul_le_mul_of_nonneg_right
      (le_max_left K B) (Real.rpow_nonneg hp.le _))
  · apply (trivial_bound hw hb Λ x y).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right K B)
      (Real.rpow_nonneg hp.le _))
    have hn : 0 ≤ level x y := log_nonneg (by linarith)
    have heta : 0 < eta₀ w β := by rw [eta_eq]; exact mul_pos (by norm_num) (amplitude_pos hw hb)
    rw [Real.rpow_def_of_pos hp,show B = _ from rfl,← exp_add,one_le_exp_iff]
    change 0 ≤ S*eta₀ w β + level x y * (-(1-ε)*eta₀ w β)
    linarith only [mul_nonneg hn (mul_pos he.pos heta).le,
      mul_lt_mul_of_pos_right (lt_of_not_ge hl) heta]

end Upper

theorem six_upper : ∀ w : ℝ, 0 < w → ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
    ∀ β : ℝ, 0 < β → β ≤ b → SixUpper w β (error C c β) := by
  intro w hw
  obtain ⟨b,C,c,hb,hC,hc,h⟩ := Upper.hot hw
  exact ⟨b,C,c,hb,hC,hc,fun β hp hu => Upper.upper hw hp (h β hp hu)⟩

end Melting.Fine
