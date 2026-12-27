import Melting.Fibers

noncomputable section
open Orientation MeasureTheory
namespace Melting.Hot
open scoped Classical

section
variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D]

def regroup (z : (A × B) × (C × D)) := ((z.1.1,z.2.1),(z.1.2,z.2.2))

lemma regroup_embedding : MeasurableEmbedding (regroup (A := A) (B := B) (C := C) (D := D)) := by
  apply MeasurableEmbedding.of_measurable_inverse (g := regroup)
  · unfold regroup; fun_prop
  · rw [Set.range_eq_univ.mpr (fun z => ⟨regroup z,rfl⟩)]
    exact MeasurableSet.univ
  · unfold regroup; fun_prop
  · intro z; rfl

lemma regroup_measure (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving regroup ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h₁ := (measurePreserving_prodAssoc b c d).symm
  have h₂ := (Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d)
  have h₃ := (measurePreserving_prodAssoc c b d).comp (h₂.comp h₁)
  have h₄ := ((MeasurePreserving.id a).prod h₃).comp (measurePreserving_prodAssoc a b (c.prod d))
  exact (measurePreserving_prodAssoc a c (b.prod d)).symm.comp h₄

lemma counts [Countable A] [Countable B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] :
    (Measure.count : Measure A).prod (Measure.count : Measure B) = Measure.count := by
  apply Measure.ext_of_singleton
  rintro ⟨a,b⟩
  rw [show ({(a,b)} : Set (A × B)) = {a} ×ˢ {b} by ext; simp,Measure.prod_prod]
  simp

lemma count_bij [Countable A] [Countable B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    {f : A → B} (h : Function.Bijective f) :
    MeasurePreserving f Measure.count Measure.count ∧ MeasurableEmbedding f := by
  have hm : Measurable f := measurable_of_countable _
  refine ⟨⟨hm,?_⟩,⟨h.1,hm,fun _ _ => (Set.to_countable _).measurableSet⟩⟩
  apply Measure.ext_of_singleton
  intro b
  obtain ⟨a,rfl⟩ := h.2 b
  rw [Measure.map_apply hm (measurableSet_singleton _),
    show f ⁻¹' {f a} = {a} by ext; simp [h.1.eq_iff]]
  simp

end

abbrev Times (Λ : Region) := ↥Λ → ℝ
def timeCell (Λ : Region) := Set.univ.pi fun _ : ↥Λ => Set.Ico (0:ℝ) 1
def ticks (Λ : Region) : Measure (Times Λ) := volume.restrict (timeCell Λ)
def moves (Λ : Region) : Measure (Disp Λ) := volume.restrict (cell Λ)
instance sf_moves (Λ : Region) : SFinite (moves Λ) := by unfold moves; infer_instance

variable {Λ : Region} {K : ℝ}

lemma time_meas (Λ : Region) : MeasurableSet (timeCell Λ) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

instance time_prob (Λ : Region) : IsProbabilityMeasure (ticks Λ) := by
  constructor; simp [ticks,timeCell,volume_pi_pi,Real.volume_Ico]

def bindSites (z : Disp Λ × Times Λ) : Sites Λ := fun i => (z.1 i,z.2 i)

lemma bind_sites_measure (Λ : Region) :
    MeasurePreserving bindSites ((moves Λ).prod (ticks Λ)) (uniform Λ) ∧
      MeasurableEmbedding (bindSites (Λ := Λ)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow V ℝ ↥Λ
  have h : MeasurePreserving e.symm volume volume :=
    (volume_measurePreserving_arrowProdEquivProdArrow V ℝ ↥Λ).symm
  have hs : e.symm ⁻¹' cubes Λ = (cell Λ) ×ˢ (timeCell Λ) := by
    ext z
    change (∀ i ∈ Set.univ, (z.1 i,z.2 i) ∈ cube) ↔ _
    simp [cube,timeCell,cell,forall_and]
  refine ⟨⟨h.measurable,?_⟩,e.symm.measurableEmbedding⟩
  change Measure.map e.symm _ = _
  rw [moves,ticks,Measure.prod_restrict,← hs,← e.symm.measurableEmbedding.restrict_map]
  change (Measure.map e.symm volume).restrict _ = _
  rw [h.map_eq]
  rfl

abbrev KSpace (Λ : Region) := KernelInts Λ × Disp Λ
abbrev Extra (Λ : Region) := (Charges Λ × Wind Λ) × Times Λ
def kref (Λ : Region) : Measure (KSpace Λ) := Measure.count.prod (moves Λ)
def extraRef (Λ : Region) : Measure (Extra Λ) := Measure.count.prod (ticks Λ)

instance kref_sf (Λ : Region) : SFinite (kref Λ) := by unfold kref moves; infer_instance
instance extra_sf (Λ : Region) : SFinite (extraRef Λ) := by unfold extraRef; infer_instance

def forgetKernel (z : KSpace Λ) : Draw Λ := (z.1.val,z.2)

lemma kernel_integral (f : Draw Λ → ℝ) (h : ∀ z : Draw Λ, qIndex Λ (embedInts Λ z.1) ≠ 0 → f z = 0) :
    (∫ z, f (forgetKernel z) ∂kref Λ) = ∫ z, f z ∂ref Λ := by
  let S := {n : Discrete Λ | qIndex Λ (embedInts Λ n) = 0}
  have he : MeasurableEmbedding (Subtype.val : KernelInts Λ → Discrete Λ) :=
    MeasurableEmbedding.subtype_coe (Set.to_countable S).measurableSet
  have hp : MeasurePreserving (Subtype.val : KernelInts Λ → Discrete Λ) Measure.count
      (Measure.count.restrict S) := by
    refine ⟨he.measurable,?_⟩
    apply Measure.ext_of_singleton
    intro n
    rw [he.map_apply,Measure.restrict_apply (measurableSet_singleton _)]
    by_cases hn : n ∈ S
    · rw [Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hn),
        show (Subtype.val : KernelInts Λ → Discrete Λ) ⁻¹' {n} = {⟨n,hn⟩}
          by ext; simp [Subtype.ext_iff]]; simp
    · have h₁ : (Subtype.val : KernelInts Λ → Discrete Λ) ⁻¹' {n} = ∅ := by
        ext m
        simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.notMem_empty,iff_false]
        exact fun heq => hn (heq ▸ m.property)
      rw [h₁,Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr hn)]; simp
  have ha : MeasurePreserving (forgetKernel (Λ := Λ)) (kref Λ)
      ((Measure.count.restrict S).prod (moves Λ)) := hp.prod (MeasurePreserving.id _)
  rw [ha.integral_comp (he.prodMap MeasurableEmbedding.id),
    Measure.restrict_prod_eq_prod_univ,← integral_indicator
      ((Set.to_countable S).measurableSet.prod MeasurableSet.univ)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z.1 ∈ S
  · rw [Set.indicator_of_mem (show z ∈ S ×ˢ Set.univ from ⟨hz,Set.mem_univ _⟩)]
  · rw [Set.indicator_of_notMem (show z ∉ S ×ˢ Set.univ from fun hh => hz hh.1),h z hz]

namespace Template
variable (L : Template Λ K)

def toEnsemble (t : Wind Λ → Wind Λ) (z : KSpace Λ × Extra Λ) : Ensemble Λ :=
  (L.combine t (z.1.1,z.2.1),bindSites (z.1.2,z.2.2))

theorem integral_split {t : Wind Λ → Wind Λ} (ht : ∀ w, treeIndex Λ (turnShift Λ (t w)) = w)
    (f : Ensemble Λ → ℝ) :
    (∫ z, f (L.toEnsemble t z) ∂(kref Λ).prod (extraRef Λ)) = ∫ z, f z ∂vol Λ := by
  obtain ⟨hb,he⟩ := count_bij (L.combine_bij ht)
  have hr := regroup_measure (Measure.count : Measure (KernelInts Λ)) (moves Λ)
    (Measure.count : Measure (Charges Λ × Wind Λ)) (ticks Λ)
  rw [counts] at hr
  obtain ⟨hs,hj⟩ := bind_sites_measure Λ
  have h : MeasurePreserving (L.toEnsemble t) ((kref Λ).prod (extraRef Λ)) (vol Λ) :=
    (hb.prod hs).comp hr
  exact h.integral_comp ((he.prodMap hj).comp regroup_embedding) _

end Template
end Melting.Hot
