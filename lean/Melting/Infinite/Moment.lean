import Melting.Infinite.Average
import Orientation.Variance

noncomputable section
open Orientation MeasureTheory Filter Real Topology
open scoped ENNReal
namespace Melting

namespace Encoding
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] [NeZero μ] {Γ : AddSubgroup G}
  {Λ : Region} {ι : Type} [Fintype ι]
  (Y : Encoding Γ Λ) (A : Plane Λ →ₗ[ℝ] EuclideanSpace ℝ ι)
  (F : Plane Λ →ₗ[ℝ] ℝ)

theorem quantitative (h : CellLaw μ Γ)
    (hi : ∀ t : ℝ, 0 < t → Integrable (gauss fun z => t * Y.cost A z) μ)
    {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hm : ∀ x, F x ^ 2 ≤ M * ‖(√t • A) x‖^2) :
    exp (-(M/4)) ≤ mean μ (fun z => t * Y.cost A z) (Y.row F) := by
  let H : Window.Data μ Γ := ⟨Y.cost A,fun x => sq_nonneg _,h,fun t ht => Y.law A (hi t ht)⟩
  let B := √t • A
  let q := fun z => t * Y.cost A z
  let K := exp (-(M/4))
  have he (z) : gauss q z = exp (-‖B (Y.val z)‖^2) := by
    simp [B,norm_smul,mul_pow,Real.sq_sqrt ht.le,gauss,q,cost]
  have hq := Y.law A (hi t ht)
  have hi' := (Y.character F).int_mul (hi t ht)
  have hk : 0 ≤ ∫ z, gauss q z * (cos (Y.row F z) - K) ∂μ := by
    apply Window.positive_integral H
    · exact hq.meas.neg.exp.mul (((Y.character F).meas.cos).sub measurable_const)
    · simp_rw [mul_sub]; exact hi'.sub ((hi t ht).mul_const K)
    · intro m hγ x
      simp only [he,row,AddMonoidHom.comp_apply,map_add,Y.vanishes m hγ,map_zero,zero_add]
    · intro z; simp [he,row]
    · intro n z
      simp only [he,show ∀ x, Y.row F x = F (Y.val x) from fun _ => rfl,map_sub]
      simpa! only [map_sub,K]  using gaussian_test B F hM hm (fun i => Y.val (z i))
  simp_rw [mul_sub] at hk
  have hx : Integrable (fun z => gauss q z * cos (Y.row F z)) μ := hi'
  rw [integral_sub hx ((hi t ht).mul_const K),integral_mul_const] at hk
  have hp : 0 < ∫ z, gauss q z ∂μ := gauss_pos hq
  exact (le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans (sub_nonneg.mp hk))

end Encoding

namespace Infinite

def approx (t x : ℝ) := 2*(1-cos (t*x))/t^2

lemma approx_lim (x : ℝ) : Tendsto (fun t => approx t x) (𝓝[≠] 0) (𝓝 (x^2)) := by
  have hl : Tendsto (fun t : ℝ => x^2-t^2*x^4/12) (𝓝[≠] 0) (𝓝 (x^2)) := by
    have h : Continuous (fun t : ℝ => x^2-t^2*x^4/12) := by fun_prop
    have hh := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply (le_div_iff₀ (sq_pos_of_ne_zero (show t ≠ 0 from ht))).mpr
    linarith only [cos_upper (t*x)]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply (div_le_iff₀ (sq_pos_of_ne_zero (show t ≠ 0 from ht))).mpr
    linarith only [one_sub_sq_div_two_le_cos (x := t*x)]

theorem moment_of_cos {μ : Measure Config} [IsProbabilityMeasure μ]
    {F : Config → ℝ} (hf : Measurable F) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t : ℝ, exp (-(t^2*C/4)) ≤ ∫ z, cos (t * F z) ∂μ) :
    Integrable (fun z => F z ^ 2) μ ∧ (∫ z, F z ^ 2 ∂μ) ≤ C/2 := by
  let A := fun t z => ENNReal.ofReal (approx t (F z))
  have hm (t) : Measurable (A t) :=
    (measurable_const.mul (measurable_const.sub (measurable_const.mul hf).cos)
      |>.div_const _).ennreal_ofReal
  have he (z) : ENNReal.ofReal (F z ^ 2) = liminf (fun t => A t z) (𝓝[≠] 0) :=
    (ENNReal.tendsto_ofReal (approx_lim (F z))).liminf_eq.symm
  have hu : (∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂μ) ≤ ENNReal.ofReal (C/2) := by
    simp_rw [he]
    refine (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' ?_)
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hi : Integrable (fun z => cos (t * F z)) μ :=
      .of_bound (measurable_const.mul hf).cos.aestronglyMeasurable 1
        (.of_forall fun _ => abs_cos_le_one _)
    have hi' : Integrable (fun z => approx t (F z)) μ :=
      (((integrable_const (1:ℝ)).sub hi).const_mul 2).div_const _
    have hn : ∀ᵐ z ∂μ, 0 ≤ approx t (F z) := .of_forall fun _ =>
      div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))) (sq_nonneg _)
    refine (ofReal_integral_eq_lintegral_ofReal hi' hn).ge.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold approx
    rw [integral_div,integral_const_mul,integral_sub (integrable_const _) hi]
    simp only [integral_const,probReal_univ,one_smul]
    apply (div_le_iff₀ (sq_pos_of_ne_zero (show t ≠ 0 from ht))).mpr
    linarith only [(add_one_le_exp _).trans (h t)]
  have hn : 0 ≤ᵐ[μ] fun z => F z ^ 2 := .of_forall fun _ => sq_nonneg _
  have hs := (hf.pow_const 2).aestronglyMeasurable (μ := μ)
  refine ⟨⟨hs,(hasFiniteIntegral_iff_ofReal hn).mpr (hu.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hs]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans (ENNReal.toReal_ofReal (by positivity)).le

variable {w E β C : ℝ} {F : Config → ℝ}

def RowBound (w E β C : ℝ) (F : Config → ℝ) : Prop :=
  ∀ Λ, IsBox Λ → ∃ L : Plane Λ →ₗ[ℝ] ℝ,
    (∀ t, F (draw Λ 0 t) = L ((encoding Λ).val t)) ∧
    ∀ x, L x ^ 2 ≤ C * ‖(√β • fullRows Λ w E) x‖^2

lemma avg_moment (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (hf : Measurable F) (hs : Stable F) (hc : 0 ≤ C) (h : RowBound w E β C F) (n : ℕ) :
    Integrable (fun z => F z ^ 2) (avg w E β n) ∧ (∫ z, F z ^ 2 ∂avg w E β n) ≤ C/2 := by
  have := avg_prob hw hE hb n
  apply moment_of_cos hf hc
  intro t
  apply avg_lower hw hE hb n (g := fun z => cos (t * F z)) (measurable_const.mul hf).cos
    (R := 1) (fun _ => abs_cos_le_one _)
  intro r _
  let Λ := box r (2*n)
  obtain ⟨L,he,hl⟩ := h Λ (rect _ _)
  have hi (u : ℝ) (hu : 0 < u) : Integrable (gauss (rawQ Λ w E u)) (ref Λ) := by
    rw [gauss_full hw hE]; exact integrable_ρ (rect _ _) hw hE hu
  have hh := (encoding Λ).quantitative (fullRows Λ w E) (t • L) (ref_law Λ)
    hi hb (M := t^2*C) (by positivity) (fun x => by
      rw [LinearMap.smul_apply,smul_eq_mul,mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl x) (sq_nonneg _))
  change exp _ ≤ mean (ref Λ) (rawQ Λ w E β) _ at hh
  rw [mean,gauss_full hw hE] at hh
  refine hh.trans_eq ?_
  change _ = expect Λ w E β _
  unfold expect massAt
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [Function.comp_apply,canonical,hs _ _,he]
  rfl

end Infinite
end Melting
