import Melting.Fine.Scalar.Symmetry

/-! Rank-one feedback in the constant longitudinal mode gives an
inverse response which is quadratic in the direction. It suffices to
approximate this relation; neither a lower bound nor a preassigned
limit of the response is needed. -/
noncomputable section
open Orientation Filter Real
open scoped Topology
namespace Melting.Fine.Scalar

variable {w β : ℝ}

lemma R_limit : Tendsto R (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa only [map_zero] using (R.continuous_of_finiteDimensional.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0 : V)}ᶜ)),by
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact R_ne hk⟩

def value (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : V) := F e e
def av (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) := (value F (1,0) + value F (0,1)) / 2

lemma coordinates (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : V) :
    value F e = e.1^2 * value F (1,0) + e.2^2 * value F (0,1) +
      e.1*e.2 * (F (1,0) (0,1) + F (0,1) (1,0)) := by
  have h : e = e.1 • ((1,0):V) + e.2 • ((0,1):V) := by ext <;> simp
  unfold value
  conv_lhs => rw [h]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]; ring

lemma orbit (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {e : V} (he : Orientation.sq e = 1) :
    value F e + value F (R e) + value F (R (R e)) = 3 * av F := by
  have h : R (R e) = -e - R e := by
    ext <;> simp [R]
    · linear_combination -e.1/4 * sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    · linear_combination -e.2/4 * sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [h,coordinates F e,coordinates F (R e),coordinates F (-e - R e)]
  simp only [av,R,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,
    Prod.snd_neg]
  simp only [Orientation.sq,dot] at he
  linear_combination
    (3/2 * (value F (1,0)+value F (0,1))) * he +
    ((e.2^2 * value F (1,0) + e.1^2 * value F (0,1) -
      e.1*e.2 * (F (1,0) (0,1) + F (0,1) (1,0))) / 2) *
        sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

lemma average_error (hw : 0 < w) (hb : 0 < β) (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {δ : ℝ}
    (h : ∀ᶠ k in 𝓝[≠] (0 : V), |coefficient w β k * value F (direction k) - 1| ≤ δ) :
    ∀ᶠ k in 𝓝[≠] (0 : V), |coefficient w β k * av F - 1| ≤ δ := by
  filter_upwards [self_mem_nhdsWithin,h,R_limit.eventually h,
    (R_limit.comp R_limit).eventually h] with k hk h₁ h₂ h₃
  simp only [Function.comp_apply,coefficient_R hw hb,direction_R,abs_le] at h₁ h₂ h₃
  have he := congrArg (fun t => coefficient w β k * t) (orbit F (direction_unit hk))
  rw [abs_le]; constructor <;> linarith only [h₁,h₂,h₃,he]

theorem vanish_of_inverse (hw : 0 < w) (hb : 0 < β)
    (h : ∀ δ : ℝ, 0 < δ → ∃ F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      ∀ᶠ k in 𝓝[≠] (0 : V), |coefficient w β k * value F (direction k) - 1| ≤ δ) :
    VanishingOscillation w β := by
  apply vanish_of_local hw hb
  intro ε hε
  obtain ⟨F,hF⟩ := h (min (1/2) (ε/2)) (by positivity)
  refine ⟨1 / av F,?_⟩
  filter_upwards [self_mem_nhdsWithin,average_error hw hb F hF] with k hk h
  obtain ⟨hl,hu⟩ := coefficient_bounds hw hb hk
  obtain ⟨ht,he⟩ := le_min_iff.mp h
  have hp : 0 < av F := pos_of_mul_pos_right (by linarith [(abs_le.mp ht).1] :
    0 < coefficient w β k * av F) hl
  have ha : 1/2 ≤ av F := by
    linarith [(abs_le.mp ht).1,mul_le_mul_of_nonneg_right hu hp.le]
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [he,mul_le_mul_of_nonneg_left ha hε.le]

theorem vanish_of_inverse_boxes (hw : 0 < w) (hb : 0 < β)
    (h : ∀ δ : ℝ, 0 < δ → ∃ F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      ∀ᶠ k in 𝓝[≠] (0 : V), ∀ᶠ n in atTop,
        |sample w β k n * value F (direction k) - 1| ≤ δ) :
    VanishingOscillation w β := by
  apply vanish_of_inverse hw hb
  intro δ hδ
  obtain ⟨F,hF⟩ := h δ hδ
  refine ⟨F,?_⟩
  filter_upwards [hF] with k hk
  exact le_of_tendsto (((sample_limit hw hb k).mul_const _).sub_const _).abs hk

end Melting.Fine.Scalar
