import Melting.Fine.Strain.Forms
import Melting.Upper.BlockMeasure

/-! Reference measure with one extra real coordinate. -/
noncomputable section
open Orientation MeasureTheory Real
open Melting.Upper.Block
namespace Melting.Fine.Upper

abbrev Space (Λ : Region) := Sample Λ × ℝ
def pad (Λ : Region) : SiteShift Λ →+ Space Λ := (Orientation.gauge Λ).prod 0
abbrev rawRef (Λ : Region) := (ambient Λ).prod (volume : Measure ℝ)
def strip (Λ : Region) : Set (Space Λ) := domain Λ ×ˢ Set.univ

private instance left (Λ : Region) : (rawRef Λ).IsAddLeftInvariant := by
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  let _ : (ambient Λ).IsAddLeftInvariant := Measure.prod.instIsAddLeftInvariant
  exact Measure.prod.instIsAddLeftInvariant

lemma domain_eq (Λ : Region) :
    IsAddFundamentalDomain (pad Λ).range (strip Λ) (rawRef Λ) := by
  apply IsAddFundamentalDomain.mk'
    (((MeasurableSet.univ.prod (cell_measurable Λ)).prod MeasurableSet.univ).nullMeasurableSet)
  intro z
  let k : SiteShift Λ := fun i => (-⌊(z.1.2 i).1⌋,-⌊(z.1.2 i).2⌋)
  have h (m) : pad Λ m + z ∈ strip Λ ↔ m = k :=
    (and_iff_left trivial).trans (gauge_iff Λ z.1 m)
  refine ⟨(pad Λ).rangeRestrict k,(h k).mpr rfl,?_⟩
  rintro ⟨g,hg⟩ hg'
  obtain ⟨m,rfl⟩ := AddMonoidHom.mem_range.mp hg
  exact Subtype.ext (congrArg (pad Λ) ((h m).mp hg'))

lemma joint_law (Λ : Region) :
    CellLaw ((reference Λ).prod (volume : Measure ℝ)) (pad Λ).range := by
  let _ : Countable (pad Λ).range := Set.countable_range (pad Λ)
  have hd := domain_eq Λ
  have he : (reference Λ).prod (volume : Measure ℝ) = (rawRef Λ).restrict (strip Λ) := by
    rw [reference_restrict,rawRef,strip,← Measure.prod_restrict,Measure.restrict_univ]
  rw [he]
  constructor
  · intro f h v
    rw [hd.setIntegral_eq (hd.vadd_of_comm v) (fun g x => h g g.prop x)]
    exact ((measurePreserving_add_left (rawRef Λ) v).setIntegral_image_emb
      (measurableEmbedding_addLeft v) f (strip Λ)).symm
  · intro f h v hi
    have ht := (hd.integrableOn_iff (hd.vadd_of_comm v)
      (fun g x => h g g.prop x)).mp hi
    have hp := ((measurePreserving_add_left (rawRef Λ) v).integrableOn_comp_preimage
      (measurableEmbedding_addLeft v) (s := (fun p => v+p) '' strip Λ) (f := f)).mpr ht
    rw [Set.preimage_image_eq _ (add_right_injective v)] at hp
    exact hp
  · intro f h
    have hi : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      ⟨measurable_neg,Measure.map_neg_eq_self _⟩
    have hn : MeasurePreserving Neg.neg (rawRef Λ) (rawRef Λ) := (neg_ambient Λ).prod hi
    have hs : IsAddFundamentalDomain (pad Λ).range (Neg.neg '' strip Λ) (rawRef Λ) := by
      apply IsAddFundamentalDomain.mk'
        (measurableEmbedding_neg.measurableSet_image'
          ((MeasurableSet.univ.prod (cell_measurable Λ)).prod MeasurableSet.univ)).nullMeasurableSet
      intro p
      have hh (m : (pad Λ).range) :
          m +ᵥ p ∈ Neg.neg '' strip Λ ↔ (-m) +ᵥ (-p) ∈ strip Λ := by
        change (∃ q ∈ strip Λ, -q = m.val+p) ↔ -m.val + -p ∈ strip Λ
        simp [neg_eq_iff_eq_neg,add_comm]
      let k : SiteShift Λ := fun i => (-⌊((-p).1.2 i).1⌋,-⌊((-p).1.2 i).2⌋)
      have hk (m) : pad Λ m + -p ∈ strip Λ ↔ m = k :=
        (and_iff_left trivial).trans (gauge_iff Λ (-p).1 m)
      refine ⟨-(pad Λ).rangeRestrict k,(hh _).mpr ?_,?_⟩
      · rw [neg_neg]; exact (hk k).mpr rfl
      · intro m hm
        obtain ⟨u,hu⟩ := AddMonoidHom.mem_range.mp (-m).property
        have ht := (hh m).mp hm
        have he := (hk u).mp (by rw [hu]; exact ht)
        apply neg_injective
        rw [neg_neg]
        exact Subtype.ext (hu.symm.trans (congrArg (pad Λ) he))
    rw [hd.setIntegral_eq hs (fun g x => h g g.prop x)]
    exact (hn.setIntegral_image_emb measurableEmbedding_neg f (strip Λ)).symm

def emb (Λ : Region) : Space Λ →+ Strain.Aug Λ :=
  ((bondsAt Λ).comp (AddMonoidHom.fst _ _)).prod (AddMonoidHom.snd _ _)

lemma emb_meas (Λ : Region) : Measurable (emb Λ) :=
  ((show Measurable (bondsAt Λ) from Measurable.of_eval fun i =>
    (cont_sampleB Λ i).measurable).comp measurable_fst).prodMk measurable_snd

lemma readable (Λ : Region) : Readable (pad Λ).range (emb Λ) := by
  refine ⟨?_,fun l => l.continuous_of_finiteDimensional.measurable.comp (emb_meas Λ)⟩
  rintro _ ⟨m,rfl⟩
  exact Strain.inject_zero _ _ ⟨m,rfl⟩

end Melting.Fine.Upper
