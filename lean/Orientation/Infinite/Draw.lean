import Orientation.Infinite.Continuity
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! The resampled measure acts on bounded measurable functions by the kernel.
Equality on bounded continuous tests identifies the measures. Applying this
identity at individual sites also recovers the half-open cell convention. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BoundedContinuousFunction
namespace Orientation.Infinite
variable {w : Core} {w₀ β R : ℝ} {g : State → ℝ}

def draw (Λ : Region) (w : Core) (β : ℝ) (μ : Measure State) : Measure State :=
  ((μ.prod (reference Λ)).withDensity fun z => ENNReal.ofReal
    (density Λ w β 0 0 z.1 z.2 / mass Λ w β 0 0 z.1)).map (fun z => fill Λ z.1 z.2)

lemma draw_integral (Λ : Region) (hw : admissibleCore w₀ w) (hb : 0 < β)
    (μ : Measure State) [IsFiniteMeasure μ] (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) :
    (∫ s, g s ∂draw Λ w β μ) = ∫ s, resample Λ w β s g ∂μ := by
  let d := fun z : State × Sample Λ => density Λ w β 0 0 z.1 z.2 / mass Λ w β 0 0 z.1
  have hd : Measurable d := (cont_dens Λ w β).measurable.div ((meas_mass Λ w β).comp measurable_fst)
  have hn (z) : 0 ≤ d z :=
    div_nonneg (density_nonneg _ _ _ _ _ _ _) (integral_nonneg (density_nonneg _ _ _ _ _ _))
  have hi : Integrable (fun z => d z * g (fill Λ z.1 z.2)) (μ.prod (reference Λ)) := by
    apply (integrable_prod_iff (hd.mul (hg.comp (cont_fill Λ).measurable)).aestronglyMeasurable).mpr
    constructor
    · filter_upwards with s
      simp only [Pi.mul_apply,Function.comp_apply,d,div_mul_eq_mul_div]
      exact (int_num Λ hw hb hg hR s).div_const _
    · simp only [Pi.mul_apply,Function.comp_apply,norm_mul,Real.norm_of_nonneg (hn _)]
      simp only [d,div_mul_eq_mul_div,
        integral_div]
      exact int_kernel Λ hw hb hg.norm (R := R) (fun s => by simpa using hR s) μ
  unfold draw
  rw [integral_map (cont_fill Λ).measurable.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  rw [integral_prod _ hi]
  simp only [d,div_mul_eq_mul_div,integral_div,resample]

lemma prob_of_one {μ : Measure State} (h : (∫ _s, (1:ℝ) ∂μ) = 1) : IsProbabilityMeasure μ := by
  rw [integral_const,smul_eq_mul,mul_one,Measure.real] at h
  have ht : μ Set.univ ≠ ⊤ := by intro ht; simp [ht] at h
  exact ⟨(ENNReal.toReal_eq_toReal_iff' ht ENNReal.one_ne_top).mp (by simpa using h)⟩

def WeakSpec (μ : Measure State) (w : Core) (β : ℝ) :=
  ∀ Λ : Region, Λ.Nonempty → ∀ g : State → ℝ, Continuous g →
    ∀ R, (∀ s, |g s| ≤ R) → (∫ s, resample Λ w β s g ∂μ) = ∫ s, g s ∂μ

variable {μ : Measure State} [IsProbabilityMeasure μ]

lemma draw_eq (hw : admissibleCore w₀ w) (hb : 0 < β)
    (H : WeakSpec μ w β) (Λ : Region) (hΛ : Λ.Nonempty) : draw Λ w β μ = μ := by
  have eq (g : State → ℝ) (hg : Continuous g) (R : ℝ) (hR : ∀ s, |g s| ≤ R) :
      (∫ s, g s ∂draw Λ w β μ) = ∫ s, g s ∂μ :=
    (draw_integral Λ hw hb μ hg.measurable hR).trans (H Λ hΛ g hg R hR)
  have : IsProbabilityMeasure (draw Λ w β μ) :=
    prob_of_one ((eq (fun _ => 1) continuous_const 1 (by simp)).trans (by simp))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  exact fun f => eq f f.continuous ‖f‖ (fun x => f.norm_coe_le_norm x)

lemma spec_ae (hw : admissibleCore w₀ w) (hb : 0 < β) (H : WeakSpec μ w β)
    (Λ : Region) (hΛ : Λ.Nonempty) {P : State → Prop} (hm : MeasurableSet {s | P s})
    (hp : ∀ s, ∀ p : Sample Λ, p.2 ∈ cell Λ → cores Λ w (fill Λ s p) ≠ ⊤ →
      P (fill Λ s p)) : ∀ᵐ s ∂μ, P s := by
  let g := {s | P s}ᶜ.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hm.compl
  have hR : ∀ s, |g s| ≤ 1 := by intro s; simp [g,Set.indicator]; split <;> simp
  have he := draw_integral Λ hw hb μ hg hR
  rw [draw_eq hw hb H Λ hΛ] at he
  have hz : (∫ s, g s ∂μ) = 0 := by
    rw [he]
    apply integral_eq_zero_of_ae
    filter_upwards with s
    have hz : ∀ᵐ p ∂reference Λ, density Λ w β 0 0 s p * g (fill Λ s p) = 0 := by
      filter_upwards [ae_cell Λ] with p hc
      by_cases h : cores Λ w (fill Λ s p) = ⊤
      · simp [density,weight,h]
      simp [g,hp s p hc h]
    rw [resample,integral_eq_zero_of_ae hz,zero_div,Pi.zero_apply]
  have hn : 0 ≤ g := fun s => by simp [g,Set.indicator]; split <;> simp
  have hi : Integrable g μ := .of_bound hg.aestronglyMeasurable 1 (.of_forall hR)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz] with s hs
  simpa [g,Set.indicator] using hs

theorem dlr_of_weak (hw : admissibleCore w₀ w) (hb : 0 < β)
    (H : WeakSpec μ w β) : DLR μ w β := by
  have ha : ∀ᵐ s ∂μ, allowed w s := by
    apply Eventually.and
    · apply ae_all_iff.mpr
      intro x
      apply spec_ae hw hb H {x} (Finset.singleton_nonempty _)
        (((measurable_pi_apply x).comp measurable_fst) (measurableSet_Ico.prod measurableSet_Ico))
      intro s p hp _
      simpa [fill,unitCell] using hp ⟨x,by simp⟩
    · apply ae_all_iff.mpr
      intro f
      let Λ : Region := {f.1,f.1+a}
      have hf : f ∈ faces Λ := by
        obtain ⟨x,b⟩ := f
        cases b <;> simp [Λ,face_up,face_down]
      apply spec_ae hw hb H Λ (by unfold Λ; simp)
        ((cont_q f).measurable (t := {z | w z ≠ ⊤}) (Set.to_countable _).measurableSet)
      exact fun _ _ _ h => ENNReal.sum_ne_top.mp h f hf
  refine ⟨inferInstance,ha,fun Λ hΛ => ⟨ha.mono (fun s hs => local_normalized Λ s hw hb hs),?_⟩⟩
  rintro g hg ⟨R,hR⟩
  have hi := draw_integral Λ hw hb μ hg hR
  rw [draw_eq hw hb H Λ hΛ] at hi
  exact ⟨int_kernel Λ hw hb hg hR _,hi.symm⟩

end Orientation.Infinite
