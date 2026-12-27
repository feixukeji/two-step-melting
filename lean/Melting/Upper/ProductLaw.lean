import Melting.Finite
import Melting.Upper.Subgroup

/-! Carry an arbitrary discrete charge array along with the reference
sample, leaving its original displacement gauge unchanged. -/
noncomputable section
open Orientation MeasureTheory
namespace Melting.Upper.Restrict
set_option linter.unusedSectionVars false

variable (Λ : Region) (I : Type) [AddCommGroup I] [Countable I]
  [MeasurableSpace I] [MeasurableSingletonClass I]

abbrev space := Sample Λ × I
def pad : SiteShift Λ →+ space Λ I := (gauge Λ).prod 0
abbrev raw := (ambient Λ).prod (Measure.count : Measure I)
def strip : Set (space Λ I) := domain Λ ×ˢ Set.univ
abbrev product := (reference Λ).prod (Measure.count : Measure I)

instance product_ne : NeZero (product Λ I) := by
  constructor
  intro he
  have h : product Λ I (({0} ×ˢ Set.univ) ×ˢ {0}) = 1 := by
    rw [product,Measure.prod_prod,slice_mass,Measure.count_singleton,one_mul]
  simp [he] at h

private instance raw_left [MeasurableAdd I] : (raw Λ I).IsAddLeftInvariant :=
  Measure.prod.instIsAddLeftInvariant

lemma product_eq : product Λ I = (raw Λ I).restrict (strip Λ I) := by
  rw [product,reference_restrict,raw,strip,← Measure.prod_restrict,Measure.restrict_univ]

def rep (p : space Λ I) : SiteShift Λ := fun i => (-⌊(p.1.2 i).1⌋,-⌊(p.1.2 i).2⌋)

lemma pad_iff (m : SiteShift Λ) (p : space Λ I) :
    pad Λ I m + p ∈ strip Λ I ↔ m = rep Λ I p :=
  (and_iff_left trivial).trans (gauge_iff Λ p.1 m)

lemma strip_domain : IsAddFundamentalDomain (pad Λ I).range (strip Λ I) (raw Λ I) := by
  apply IsAddFundamentalDomain.mk'
    (((MeasurableSet.univ.prod (cell_measurable Λ)).prod MeasurableSet.univ).nullMeasurableSet)
  intro p
  refine ⟨(pad Λ I).rangeRestrict (rep Λ I p),(pad_iff _ _ _ _).mpr rfl,?_⟩
  rintro ⟨x,hx⟩ h
  obtain ⟨m,rfl⟩ := AddMonoidHom.mem_range.mp hx
  exact Subtype.ext (congrArg (pad Λ I) ((pad_iff _ _ m p).mp h))

instance space_neg : MeasurableNeg (space Λ I) := by
  exact ⟨(measurable_fst.neg).prodMk ((measurable_of_countable (fun x : I => -x)).comp measurable_snd)⟩

instance space_add : MeasurableAdd₂ (space Λ I) := by
  constructor
  exact (measurable_fst.fst.add measurable_snd.fst).prodMk
    ((measurable_of_countable (fun y : I × I => y.1+y.2)).comp
      (measurable_fst.snd.prodMk measurable_snd.snd))

instance space_add_one : MeasurableAdd (space Λ I) :=
  ⟨fun _ => measurable_const.add measurable_id,fun _ => measurable_id.add measurable_const⟩

variable [MeasurableNeg I]

lemma strip_neg : IsAddFundamentalDomain (pad Λ I).range (Neg.neg '' strip Λ I) (raw Λ I) := by
  apply IsAddFundamentalDomain.mk'
    (measurableEmbedding_neg.measurableSet_image'
      ((MeasurableSet.univ.prod (cell_measurable Λ)).prod MeasurableSet.univ)).nullMeasurableSet
  intro p
  have he (m : (pad Λ I).range) :
      m +ᵥ p ∈ Neg.neg '' strip Λ I ↔ (-m) +ᵥ (-p) ∈ strip Λ I := by
    change (∃ q ∈ strip Λ I, -q = m.val+p) ↔ -m.val + -p ∈ strip Λ I
    simp [neg_eq_iff_eq_neg,add_comm]
  refine ⟨-(pad Λ I).rangeRestrict (rep Λ I (-p)),(he _).mpr ?_,?_⟩
  · rw [neg_neg]; exact (pad_iff _ _ _ _).mpr rfl
  · intro m hm
    obtain ⟨r,hr⟩ := AddMonoidHom.mem_range.mp (-m).property
    have hh : r = rep Λ I (-p) := (pad_iff _ _ _ _).mp (by rw [hr]; exact (he m).mp hm)
    apply neg_injective
    rw [neg_neg]
    exact Subtype.ext (hr.symm.trans (congrArg (pad Λ I) hh))

theorem product_law [MeasurableAdd I] : CellLaw (product Λ I) (pad Λ I).range := by
  let _ : Countable (pad Λ I).range := Set.countable_range (pad Λ I)
  have hd := strip_domain Λ I
  rw [product_eq]
  constructor
  · intro f h v
    rw [hd.setIntegral_eq (hd.vadd_of_comm v) (fun g x => h g g.prop x)]
    exact ((measurePreserving_add_left (raw Λ I) v).setIntegral_image_emb
      (measurableEmbedding_addLeft v) f (strip Λ I)).symm
  · intro f h v hi
    have he := (hd.integrableOn_iff (hd.vadd_of_comm v)
      (fun g x => h g g.prop x)).mp hi
    have ht := ((measurePreserving_add_left (raw Λ I) v).integrableOn_comp_preimage
      (measurableEmbedding_addLeft v) (s := (fun x => v+x) '' strip Λ I) (f := f)).mpr he
    rw [Set.preimage_image_eq _ (add_right_injective v)] at ht
    exact ht
  · intro f h
    have hi : MeasurePreserving Neg.neg (Measure.count : Measure I) Measure.count :=
      ⟨measurable_neg,Measure.map_neg_eq_self _⟩
    have hn : MeasurePreserving Neg.neg (raw Λ I) (raw Λ I) := (neg_ambient Λ).prod hi
    rw [hd.setIntegral_eq (strip_neg Λ I) (fun g x => h g g.prop x)]
    exact (hn.setIntegral_image_emb measurableEmbedding_neg f (strip Λ I)).symm

end Melting.Upper.Restrict
