import Melting.Liquid
import Melting.Quadratic

noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Hot

abbrev Bonds (Λ : Region) := ↥(edges Λ) → Offset
abbrev Ensemble (Λ : Region) := Modes Λ × Sites Λ

variable {Λ : Region}

def link (Λ : Region) : Sites Λ →ₗ[ℝ] Bonds Λ where
  toFun z i := siteLink z i
  map_add' z w := by ext <;> simp [siteLink,extend_add] <;> ring
  map_smul' r z := by ext <;> simp [siteLink,extend_smul] <;> ring

def jump (Λ : Region) : Lifts Λ →+ Modes Λ where
  toFun z e :=
    let i := zeroExtend z (tail e)
    let j := zeroExtend z (head e)
    (i.1 - j.1 + i.2 • (head e - tail e), j.2-i.2)
  map_zero' := by
    have h (x : T) : zeroExtend (0 : Lifts Λ) x = 0 := by simp [zeroExtend]
    ext <;> simp [h]
  map_add' z w := by
    have h (x : T) : zeroExtend (z+w) x = zeroExtend z x + zeroExtend w x := by
      unfold zeroExtend; split <;> simp
    ext <;> simp [h] <;> ring

def shiftPair (Λ : Region) := (jump Λ).prod (lifts Λ)

def injectModes (Λ : Region) : Modes Λ →+ Bonds Λ where
  toFun n i := castLabel (n i)
  map_zero' := by ext <;> simp [castLabel]
  map_add' := by intros; ext <;> simp [castLabel]

def Y (Λ : Region) : Ensemble Λ →+ Bonds Λ where
  toFun z := injectModes Λ z.1 + link Λ z.2
  map_zero' := by simp
  map_add' x y := by simp; abel

lemma link_jump (m : Lifts Λ) :
    injectModes Λ (jump Λ m) + link Λ (lifts Λ m) = 0 := by
  ext e <;> simp [injectModes,jump,castLabel,link,siteLink,extend_cast] <;> ring

instance pairBorel (Λ : Region) : BorelSpace (Ensemble Λ) :=
  Prod.borelSpace (α := Modes Λ) (β := Sites Λ)

instance pairNeg (Λ : Region) : MeasurableNeg (Ensemble Λ) :=
  ⟨continuous_neg.measurable⟩

instance pairAdd (Λ : Region) : MeasurableAdd₂ (Ensemble Λ) :=
  ⟨(continuous_fst.add continuous_snd).measurable⟩

lemma continuous_Y (Λ : Region) : Continuous (Y Λ) :=
  ((continuous_of_discreteTopology (f := injectModes Λ)).comp continuous_fst).add
    ((link Λ).continuous_of_finiteDimensional.comp continuous_snd)

lemma Y_readable (Λ : Region) : Readable (shiftPair Λ).range (Y Λ) := by
  refine ⟨?_,fun l => (l.continuous_of_finiteDimensional.comp (continuous_Y Λ)).measurable⟩
  rintro _ ⟨m,rfl⟩
  exact link_jump m

def vol (Λ : Region) : Measure (Ensemble Λ) := Measure.count.prod (uniform Λ)
abbrev ambientPair (Λ : Region) : Measure (Ensemble Λ) := Measure.count.prod volume
def pairCell (Λ : Region) : Set (Ensemble Λ) := Set.univ ×ˢ cubes Λ
instance pairSF (Λ : Region) : SFinite (vol Λ) := by unfold vol; infer_instance
instance pairNZ (Λ : Region) : NeZero (vol Λ) := by
  constructor; intro h
  have hh : vol Λ ({0} ×ˢ Set.univ) = 1 := by simp [vol,Measure.prod_prod]
  simp [h] at hh

lemma pair_restrict (Λ : Region) : vol Λ = (ambientPair Λ).restrict (pairCell Λ) := by
  rw [pairCell,ambientPair,← Measure.prod_restrict,Measure.restrict_univ]; rfl

lemma pair_iff (Λ : Region) (z : Ensemble Λ) (m : Lifts Λ) :
    shiftPair Λ m + z ∈ pairCell Λ ↔
    m = fun i => ((-⌊(z.2 i).1.1⌋,-⌊(z.2 i).1.2⌋),-⌊(z.2 i).2⌋) :=
  and_iff_right trivial |>.trans (lifts_iff z.2 m)

variable (Λ)
theorem pair_domain (Λ : Region) :
    IsAddFundamentalDomain (shiftPair Λ).range (pairCell Λ) (ambientPair Λ) := by
  apply IsAddFundamentalDomain.mk'
    ((MeasurableSet.univ.prod (cubes_meas Λ)).nullMeasurableSet)
  intro p
  let k : Lifts Λ := fun i => ((-⌊(p.2 i).1.1⌋,-⌊(p.2 i).1.2⌋),-⌊(p.2 i).2⌋)
  refine ⟨(shiftPair Λ).rangeRestrict k,(pair_iff Λ p k).mpr rfl,?_⟩
  rintro ⟨g,hg⟩ h
  obtain ⟨m,rfl⟩ := AddMonoidHom.mem_range.mp hg
  have he : m = k := (pair_iff Λ p m).mp h
  exact Subtype.ext (congrArg (shiftPair Λ) he)

private instance ambient_left (Λ : Region) : (ambientPair Λ).IsAddLeftInvariant := by
  unfold ambientPair
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  let _ : (volume : Measure Offset).IsAddLeftInvariant := Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure V)) (ν := (volume : Measure ℝ))
  apply Measure.prod.instIsAddLeftInvariant

theorem pair_integral {Λ : Region} (f : Ensemble Λ → ℝ)
    (hf : ∀ m p, f (shiftPair Λ m + p) = f p) (v : Ensemble Λ) :
    (∫ p, f (v+p) ∂vol Λ) = ∫ p, f p ∂vol Λ := by
  let _ : Countable (shiftPair Λ).range := Set.countable_range (shiftPair Λ)
  have h := pair_domain Λ
  have h' := h.vadd_of_comm v
  have hi (g : (shiftPair Λ).range) (p : Ensemble Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val + p) = _
    rw [← hm,hf]
  rw [pair_restrict, h.setIntegral_eq h' hi]
  exact ((measurePreserving_add_left (ambientPair Λ) v).setIntegral_image_emb
    (measurableEmbedding_addLeft v) f (pairCell Λ)).symm

theorem pair_integrable {Λ : Region} (f : Ensemble Λ → ℝ)
    (hf : ∀ m p, f (shiftPair Λ m + p) = f p) (v : Ensemble Λ)
    (hi : Integrable f (vol Λ)) :
    Integrable (fun p => f (v+p)) (vol Λ) := by
  let _ : Countable (shiftPair Λ).range := Set.countable_range (shiftPair Λ)
  have h := pair_domain Λ
  have h' := h.vadd_of_comm v
  have he (g : (shiftPair Λ).range) (p : Ensemble Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val + p) = _
    rw [← hm,hf]
  rw [pair_restrict] at hi ⊢
  have ht := (h.integrableOn_iff h' he).mp hi
  have hp := ((measurePreserving_add_left (ambientPair Λ) v).integrableOn_comp_preimage
    (measurableEmbedding_addLeft v) (s := (fun p => v+p) '' pairCell Λ) (f := f)).mpr ht
  rw [Set.preimage_image_eq _ (add_right_injective v)] at hp
  exact hp



lemma pair_neg_ambient (Λ : Region) : MeasurePreserving Neg.neg (ambientPair Λ) (ambientPair Λ) := by
  have hh : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  let _ : (volume : Measure Offset).IsNegInvariant := ⟨((hh.prod hh).prod hh).map_eq⟩
  have hi : MeasurePreserving Neg.neg (volume : Measure (Sites Λ)) volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  have hm : MeasurePreserving Neg.neg (Measure.count : Measure (Modes Λ)) Measure.count :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  exact hm.prod hi

lemma pair_neg_domain (Λ : Region) :
    IsAddFundamentalDomain (shiftPair Λ).range (Neg.neg '' pairCell Λ) (ambientPair Λ) := by
  apply IsAddFundamentalDomain.mk'
    (measurableEmbedding_neg.measurableSet_image' (MeasurableSet.univ.prod
      (cubes_meas Λ))).nullMeasurableSet
  intro p
  have he (m : (shiftPair Λ).range) :
      m +ᵥ p ∈ Neg.neg '' pairCell Λ ↔ (-m) +ᵥ (-p) ∈ pairCell Λ := by
    change (∃ q ∈ pairCell Λ, -q = m.val + p) ↔ -m.val + -p ∈ pairCell Λ
    simp [neg_eq_iff_eq_neg,add_comm]
  let k : Lifts Λ := fun i => ((-⌊((-p).2 i).1.1⌋,-⌊((-p).2 i).1.2⌋),-⌊((-p).2 i).2⌋)
  refine ⟨-(shiftPair Λ).rangeRestrict k,(he _).mpr ?_,?_⟩
  · rw [neg_neg]
    exact (pair_iff Λ (-p) k).mpr rfl
  · intro m hm
    have h := (he m).mp hm
    obtain ⟨r,hr⟩ := AddMonoidHom.mem_range.mp (-m).property
    have he' : r = k := (pair_iff Λ (-p) r).mp (by rw [hr]; exact h)
    apply neg_injective
    rw [neg_neg]
    exact Subtype.ext (hr.symm.trans (congrArg (shiftPair Λ) he'))

theorem pair_inversion (f : Ensemble Λ → ℝ)
    (hf : ∀ m p, f (shiftPair Λ m + p) = f p) :
    (∫ p, f (-p) ∂vol Λ) = ∫ p, f p ∂vol Λ := by
  let _ : Countable (shiftPair Λ).range := Set.countable_range (shiftPair Λ)
  have hi (g : (shiftPair Λ).range) (p : Ensemble Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val+p) = _
    rw [← hm,hf]
  rw [pair_restrict, (pair_domain Λ).setIntegral_eq (pair_neg_domain Λ) hi]
  exact ((pair_neg_ambient Λ).setIntegral_image_emb measurableEmbedding_neg f (pairCell Λ)).symm

lemma pair_law : CellLaw (vol Λ) (shiftPair Λ).range :=
  ⟨fun f h => pair_integral f (fun m => h _ ⟨m,rfl⟩),
   fun f h => pair_integrable f (fun m => h _ ⟨m,rfl⟩),
   fun f h => pair_inversion Λ f (fun m => h _ ⟨m,rfl⟩)⟩


end Melting.Hot
