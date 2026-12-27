import Melting.GammaSection
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open Orientation MeasureTheory Real
open scoped ENNReal
namespace Melting.Hot

variable {Λ : Region}

lemma costQ_gauge (m : SiteShift Λ) (z : Draw Λ) :
    costQ (drawGauge Λ m+z) = costQ z :=
  (charge_rows Λ).gauge Finset.univ _ ⟨m,rfl⟩ z

def mixedCell (Λ : Region) :=
  ({z : Draw Λ | costQ z = 0} ∩ smaller Λ) ∪
  ({z : Draw Λ | costQ z = 0}ᶜ ∩ fullDomain Λ)

lemma mixed_meas (Λ : Region) : MeasurableSet (mixedCell Λ) := by
  have hs : MeasurableSet {z : Draw Λ | costQ z = 0} :=
    measurableSet_eq_fun ((charge_rows Λ).measurable _) measurable_const
  exact (hs.inter (smaller_meas _)).union
    (hs.compl.inter (MeasurableSet.univ.prod (cell_measurable _)))

lemma mixed_iff (z : Draw Λ) (m : SiteShift Λ) : drawGauge Λ m + z ∈ mixedCell Λ ↔
    if costQ z = 0 then drawGauge Λ m + z ∈ smaller Λ else drawGauge Λ m + z ∈ fullDomain Λ := by
  by_cases h : costQ z = 0 <;> simp [mixedCell,costQ_gauge,h]

theorem mixed_fundamental (hΛ : IsBox Λ) :
    IsAddFundamentalDomain (drawGauge Λ).range (mixedCell Λ) (fullAmbient Λ) := by
  apply IsAddFundamentalDomain.mk' (mixed_meas _).nullMeasurableSet
  intro z
  have he : ∃! m : SiteShift Λ, drawGauge Λ m + z ∈ mixedCell Λ := by
    by_cases h : costQ z = 0
    · simp only [mixed_iff,h,↓reduceIte]; exact gamma_iff hΛ z h
    · simp only [mixed_iff,h,↓reduceIte,lift_iff]; exact existsUnique_eq
  obtain ⟨m,hm,hu⟩ := he
  refine ⟨(drawGauge Λ).rangeRestrict m,hm,?_⟩
  rintro ⟨g,hg⟩ h
  obtain ⟨n,rfl⟩ := AddMonoidHom.mem_range.mp hg
  exact Subtype.ext (congrArg (drawGauge Λ) (hu n h))

lemma gamma_domain_integral (hΛ : IsBox Λ) (f : Draw Λ → ℝ)
    (hg : ∀ m z, f (drawGauge Λ m+z) = f z)
    (h₀ : ∀ z, costQ z ≠ 0 → f z = 0) :
    (∫ z, f z ∂ref Λ) = ∫ z in smaller Λ, f z ∂fullAmbient Λ := by
  let _ : Countable (drawGauge Λ).range := Set.countable_range (drawGauge Λ)
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  let _ : (fullAmbient Λ).IsAddLeftInvariant := by
    unfold fullAmbient; apply Measure.prod.instIsAddLeftInvariant
  have hi (g : (drawGauge Λ).range) (p : Draw Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val+p) = _
    rw [← hm,hg]
  rw [ref_restrict,(draw_domain Λ).setIntegral_eq (mixed_fundamental hΛ) hi,
    ← integral_indicator (mixed_meas Λ),← integral_indicator (smaller_meas Λ)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : costQ z = 0
  · by_cases hz : z ∈ smaller Λ
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z ∈ mixedCell Λ from .inl ⟨h,hz⟩)]
    · have he : z ∉ mixedCell Λ := fun he => he.elim (fun q => hz q.2) (fun q => q.1 h)
      rw [Set.indicator_of_notMem he,Set.indicator_of_notMem hz]
  · simp [Set.indicator,h₀ z h]

def jac (Λ : Region) := |(LinearMap.det (rotateD Λ).toLinearMap)⁻¹|

lemma jac_pos (Λ : Region) : 0 < jac Λ :=
  abs_pos.mpr (inv_ne_zero (rotateD Λ).isUnit_det'.ne_zero)

lemma int_embed (Λ : Region) : MeasurableEmbedding (rotateInt Λ) :=
  ⟨rotateInt_inj _,measurable_of_countable _,fun _ _ => (Set.to_countable _).measurableSet⟩

lemma remap_discrete (Λ : Region) :
    (Measure.count.map (rotateInt Λ)) = Measure.count.restrict (Set.range (rotateInt Λ)) := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (int_embed _).measurable (measurableSet_singleton _),
    Measure.restrict_apply (measurableSet_singleton _)]
  by_cases hn : n ∈ Set.range (rotateInt Λ)
  · rw [Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hn)]
    obtain ⟨m,rfl⟩ := hn
    rw [show (rotateInt Λ) ⁻¹' {rotateInt Λ m} = {m} by ext; simp [(rotateInt_inj Λ).eq_iff]]
    simp
  · have h : (rotateInt Λ) ⁻¹' {n} = ∅ := by
      ext m; simp; exact fun he => hn ⟨m,he⟩
    rw [h,Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr hn)]

lemma remap_continuous (Λ : Region) :
    (volume.restrict (cell Λ)).map (rotateD Λ) =
    ENNReal.ofReal (jac Λ) • volume.restrict (rotateD Λ '' cell Λ) := by
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have he : MeasurableEmbedding (rotateD Λ) :=
    (rotateD Λ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hm : (volume : Measure (Disp Λ)).map (rotateD Λ) =
      ENNReal.ofReal (jac Λ) • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ (rotateD Λ).isUnit_det'.ne_zero
  have h := he.restrict_map volume (rotateD Λ '' cell Λ)
  rw [Set.preimage_image_eq _ (rotateD Λ).injective,hm,Measure.restrict_smul] at h
  exact h.symm

lemma transport_integral (hΛ : IsBox Λ) (f : Draw Λ → ℝ)
    (hg : ∀ m z, f (drawGauge Λ m+z) = f z)
    (h₀ : ∀ z, costQ z ≠ 0 → f z = 0) :
    (∫ z, f (transport Λ z) ∂ref Λ) = jac Λ * ∫ z, f z ∂ref Λ := by
  have he : MeasurableEmbedding (rotateD Λ) :=
    (rotateD Λ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  change (∫ z, f (Prod.map (rotateInt Λ) (rotateD Λ) z) ∂ref Λ) = _
  rw [gamma_domain_integral hΛ f hg h₀,← ((int_embed Λ).prodMap he).integral_map,ref,
    ← Measure.map_prod_map _ _ (int_embed _).measurable he.measurable,remap_discrete,
    remap_continuous,Measure.prod_smul_right,Measure.prod_restrict,integral_smul_measure,
    ENNReal.toReal_ofReal (jac_pos Λ).le,smul_eq_mul]
  rfl

end Melting.Hot
