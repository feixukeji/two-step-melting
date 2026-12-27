import Melting.Infinite.Relabel
import Melting.Infinite.Translation

noncomputable section
open Orientation MeasureTheory Filter
open scoped ENNReal BoundedContinuousFunction
namespace Melting.Infinite
variable {Λ : Region} {w E β R : ℝ} {g : Config → ℝ}

def law (Λ : Region) (w E β : ℝ) (μ : Measure Config) : Measure Config :=
  ((μ.prod (ref Λ)).withDensity fun z => ENNReal.ofReal
    (ρ Λ w E β z.1 z.2 / massAt Λ w E β z.1)).map (fun z => draw Λ z.1 z.2)

lemma law_integral (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (μ : Measure Config) [IsFiniteMeasure μ] (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) :
    (∫ s, g s ∂law Λ w E β μ) = ∫ s, K Λ w E β s g ∂μ := by
  let d := fun z : Config × Draw Λ => ρ Λ w E β z.1 z.2 / massAt Λ w E β z.1
  have hd : Measurable d := (cont_ρ Λ w E β).measurable.div ((meas_mass Λ w E β).comp measurable_fst)
  have hn (z) : 0 ≤ d z :=
    div_nonneg (Real.exp_pos _).le (mass_pos hΛ hw hE hb _).le
  have hi : Integrable (fun z => d z * g (draw Λ z.1 z.2)) (μ.prod (ref Λ)) := by
    apply (integrable_prod_iff (hd.mul (hg.comp (cont_draw Λ).measurable)).aestronglyMeasurable).mpr
    constructor
    · filter_upwards with s
      simp only [Pi.mul_apply,Function.comp_apply,d,div_mul_eq_mul_div]
      exact (int_num hΛ hw hE hb hg hR s).div_const _
    · simp only [Pi.mul_apply,Function.comp_apply,norm_mul,Real.norm_of_nonneg (hn _)]
      simp only [d,div_mul_eq_mul_div,
        integral_div]
      exact int_K hΛ hw hE hb hg.norm (M := R) (fun s => by simpa using hR s) μ
  unfold law
  rw [integral_map (cont_draw Λ).measurable.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  rw [integral_prod _ hi]
  simp only [d,div_mul_eq_mul_div,integral_div,K]

lemma prob_of_one {μ : Measure Config} (h : (∫ _s, (1:ℝ) ∂μ) = 1) : IsProbabilityMeasure μ := by
  rw [integral_const,smul_eq_mul,mul_one,Measure.real] at h
  have ht : μ Set.univ ≠ ⊤ := by intro ht; simp [ht] at h
  exact ⟨(ENNReal.toReal_eq_toReal_iff' ht ENNReal.one_ne_top).mp (by simpa using h)⟩


lemma K_one (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (z : Config) :
    K Λ w E β z (fun _ => 1) = 1 := by
  simp only [K,mul_one]
  exact div_self (mass_pos hΛ hw hE hb _).ne'

variable {μ : Measure Config} [IsProbabilityMeasure μ]

lemma law_prob (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    IsProbabilityMeasure (law Λ w E β μ) := by
  apply prob_of_one
  rw [law_integral hΛ hw hE hb _ measurable_const (R := 1) (by simp)]
  simp [K_one hΛ hw hE hb]

def WeakSpec (μ : Measure Config) (w E β : ℝ) :=
  ∀ Λ, IsBox Λ → ∀ F : Config → ℝ, Stable F → Continuous F →
    ∀ M, (∀ z, |F z| ≤ M) → (∫ z, K Λ w E β z F ∂μ) = ∫ z, F z ∂μ

lemma can_law (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (H : WeakSpec μ w E β) :
    (law Λ w E β μ).map canonical = μ.map canonical := by
  have := law_prob (μ := μ) hΛ hw hE hb
  have he : (law Λ w E β μ).map anchor = μ.map anchor := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hm := f.continuous.measurable.aestronglyMeasurable (μ := (law Λ w E β μ).map anchor)
    rw [integral_map cont_anchor.measurable.aemeasurable hm,
      integral_map cont_anchor.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    have hf : Continuous (fun z => f (anchor z)) := f.continuous.comp cont_anchor
    have hR : ∀ z, |f (anchor z)| ≤ ‖f‖ := fun z => f.norm_coe_le_norm _
    have hs : Stable (fun z => f (anchor z)) := fun n z => congrArg f (anchor_ng n z)
    exact (law_integral hΛ hw hE hb _ hf.measurable hR).trans (H Λ hΛ _ hs hf _ hR)
  have ha : canonical ∘ anchor = canonical := funext fun z => canonical_ng _ z
  have hh := congrArg (Measure.map canonical) he
  rwa [Measure.map_map meas_canonical cont_anchor.measurable,
    Measure.map_map meas_canonical cont_anchor.measurable,ha] at hh

lemma dlr_integral (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (H : WeakSpec μ w E β) (hg : Measurable g) (hR : ∀ z, |g z| ≤ R) :
    (∫ z, redraw Λ w E β z g ∂μ.map canonical) = ∫ z, g z ∂μ.map canonical := by
  let F := g ∘ canonical
  have hf : Measurable F := hg.comp meas_canonical
  have hs : Stable F := fun n z => congrArg g (canonical_ng n z)
  change (∫ z, K Λ w E β z F ∂μ.map canonical) = _
  rw [integral_map meas_canonical.aemeasurable (meas_K Λ w E β hf).aestronglyMeasurable]
  have he (z) : K Λ w E β (canonical z) F = K Λ w E β z F :=
    stable_K hΛ w E β hs _ z
  simp_rw [he]
  rw [← law_integral hΛ hw hE hb μ hf (R := R) (fun _ => hR _),← can_law hΛ hw hE hb H,
    integral_map meas_canonical.aemeasurable hg.aestronglyMeasurable]
  rfl

theorem gibbs_of_weak (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (H : WeakSpec μ w E β) : Gibbs w E β (μ.map canonical) := by
  have hp : IsProbabilityMeasure (μ.map canonical) := ⟨by rw [Measure.map_apply meas_canonical MeasurableSet.univ]; simp⟩
  refine ⟨hp,Eventually.and ?_ ?_,fun Λ hΛ =>
    ⟨.of_forall fun z => ⟨mass_pos hΛ hw hE hb z,int_ρ hΛ hw hE hb z⟩,?_⟩⟩
  · apply ae_all_iff.mpr
    intro x
    let S := {z : Config | z.1.1 x ∈ unitCell}
    have hm : MeasurableSet S := ((measurable_pi_apply x).comp measurable_fst.fst)
      (measurableSet_Ico.prod measurableSet_Ico)
    let f := Sᶜ.indicator (fun _ => (1:ℝ))
    have hf : Measurable f := measurable_const.indicator hm.compl
    have hR : ∀ z, |f z| ≤ 1 := by intro z; simp [f,Set.indicator]; split <;> simp
    have hz : (∫ z, f z ∂μ.map canonical) = 0 := by
      rw [← dlr_integral (rect x 0) hw hE hb H hf hR]
      apply integral_eq_zero_of_ae
      filter_upwards with z
      have he : ∀ᵐ t ∂ref (box x 0), ρ (box x 0) w E β z t *
          f (canonical (draw (box x 0) z t)) = 0 := by
        filter_upwards [ref_cell (box x 0)] with t ht
        have hs : canonical (draw (box x 0) z t) ∈ S := by
          change (fill (box x 0) z.1 (t.1.1,t.2)).1 x ∈ unitCell
          simpa only [fill,Orientation.Infinite.center_mem,↓reduceDIte] using
            ht ⟨x,Orientation.Infinite.center_mem _ _⟩
        simp [f,hs]
      rw [redraw,integral_eq_zero_of_ae he,zero_div,Pi.zero_apply]
    have hn : 0 ≤ f := fun z => by simp [f,Set.indicator]; split <;> simp
    have hi : Integrable f (μ.map canonical) := .of_bound hf.aestronglyMeasurable 1 (.of_forall hR)
    filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz] with z hz'
    simpa [f,Set.indicator,S] using hz'
  · have hm : MeasurableSet {z : Config | ∀ x, Ω z x / √3 ∈ Set.Ico (0:ℝ) 1} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x => ((cont_Ω x).measurable.div_const _) measurableSet_Ico
    exact (ae_map_iff meas_canonical.aemeasurable hm).mpr (.of_forall canonical_angle)
  · rintro F hF ⟨M,hM⟩
    exact ⟨int_K hΛ hw hE hb (hF.comp meas_canonical) (M := M) (fun _ => hM _) _,
      dlr_integral hΛ hw hE hb H hF hM⟩

omit [IsProbabilityMeasure μ] in
lemma ti_can (h : TI μ) : TI (μ.map canonical) := by
  intro r
  rw [Measure.map_map (cont_translate r).measurable meas_canonical,
    show translate r ∘ canonical = canonical ∘ translate r from funext (tr_can r),
    ← Measure.map_map meas_canonical (cont_translate r).measurable,h r]

end Melting.Infinite
