import Melting.TwoCopy

/-! The displacement fundamental domain, with the angular tree section
left fixed. The second, independent, discrete coordinate is carried along. -/
noncomputable section
open MeasureTheory Orientation
namespace Melting

variable (Λ : Region)

def embedSample : Sample Λ →+ Draw Λ where
  toFun z := ((z.1,0),z.2)
  map_zero' := rfl
  map_add' := by intros; simp

def drawGauge := (embedSample Λ).comp (Orientation.gauge Λ)
def fullDomain : Set (Draw Λ) := Set.univ ×ˢ cell Λ
abbrev fullAmbient : Measure (Draw Λ) := Measure.count.prod volume

lemma lift_iff (z : Draw Λ) (m : SiteShift Λ) : drawGauge Λ m + z ∈ fullDomain Λ ↔
    m = fun i => (-⌊(z.2 i).1⌋,-⌊(z.2 i).2⌋) :=
  gauge_iff Λ (z.1.1,z.2) m

instance sf_ref : SFinite (ref Λ) := by unfold ref; infer_instance

lemma ref_restrict : ref Λ = (fullAmbient Λ).restrict (fullDomain Λ) := by
  rw [fullDomain,fullAmbient,← Measure.prod_restrict,Measure.restrict_univ]; rfl

theorem draw_domain (Λ : Region) :
    IsAddFundamentalDomain (drawGauge Λ).range (fullDomain Λ) (fullAmbient Λ) := by
  apply IsAddFundamentalDomain.mk'
    ((MeasurableSet.univ.prod (cell_measurable Λ)).nullMeasurableSet)
  intro p
  let k : SiteShift Λ := fun i => (-⌊(p.2 i).1⌋,-⌊(p.2 i).2⌋)
  refine ⟨(drawGauge Λ).rangeRestrict k,(lift_iff Λ p k).mpr rfl,?_⟩
  rintro ⟨g,hg⟩ h
  obtain ⟨m,rfl⟩ := AddMonoidHom.mem_range.mp hg
  have he : m = k := (lift_iff Λ p m).mp h
  exact Subtype.ext (congrArg (drawGauge Λ) he)

instance drawAdd (Λ : Region) : MeasurableAdd₂ (Draw Λ) := by
  constructor
  exact ((measurable_of_countable (fun z : Discrete Λ × Discrete Λ => z.1+z.2)).comp
    (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk (measurable_fst.snd.add measurable_snd.snd)

instance drawNeg (Λ : Region) : MeasurableNeg (Draw Λ) := by
  constructor
  exact ((measurable_of_countable (fun z : Discrete Λ => -z)).comp measurable_fst).prodMk measurable_snd.neg

private instance draw_add (Λ : Region) : MeasurableAdd (Draw Λ) :=
  ⟨fun _ => measurable_const.add measurable_id,
    fun _ => measurable_id.add measurable_const⟩

private instance ambient_left (Λ : Region) : (fullAmbient Λ).IsAddLeftInvariant := by
  unfold fullAmbient
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  apply Measure.prod.instIsAddLeftInvariant

theorem move_integral {Λ : Region} (f : Draw Λ → ℝ)
    (hf : ∀ m p, f (drawGauge Λ m + p) = f p) (v : Draw Λ) :
    (∫ p, f (v+p) ∂ref Λ) = ∫ p, f p ∂ref Λ := by
  let _ : Countable (drawGauge Λ).range := Set.countable_range (drawGauge Λ)
  have h := draw_domain Λ
  have h' := h.vadd_of_comm v
  have hi (g : (drawGauge Λ).range) (p : Draw Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val + p) = _
    rw [← hm,hf]
  rw [ref_restrict, h.setIntegral_eq h' hi]
  exact ((measurePreserving_add_left (fullAmbient Λ) v).setIntegral_image_emb
    (measurableEmbedding_addLeft v) f (fullDomain Λ)).symm

theorem move_integrable {Λ : Region} (f : Draw Λ → ℝ)
    (hf : ∀ m p, f (drawGauge Λ m + p) = f p) (v : Draw Λ)
    (hi : Integrable f (ref Λ)) :
    Integrable (fun p => f (v+p)) (ref Λ) := by
  let _ : Countable (drawGauge Λ).range := Set.countable_range (drawGauge Λ)
  have h := draw_domain Λ
  have h' := h.vadd_of_comm v
  have he (g : (drawGauge Λ).range) (p : Draw Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val + p) = _
    rw [← hm,hf]
  rw [ref_restrict] at hi ⊢
  have ht := (h.integrableOn_iff h' he).mp hi
  have hp := ((measurePreserving_add_left (fullAmbient Λ) v).integrableOn_comp_preimage
    (measurableEmbedding_addLeft v) (s := (fun p => v+p) '' fullDomain Λ) (f := f)).mpr ht
  rw [Set.preimage_image_eq _ (add_right_injective v)] at hp
  exact hp


lemma draw_neg_ambient (Λ : Region) : MeasurePreserving Neg.neg (fullAmbient Λ) (fullAmbient Λ) := by
  have hs : MeasurePreserving Neg.neg (Measure.count : Measure (Discrete Λ)) Measure.count :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  let _ : (volume : Measure V).IsNegInvariant := by
    have h : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      ⟨measurable_neg,Measure.map_neg_eq_self _⟩
    exact ⟨(h.prod h).map_eq⟩
  have hz : MeasurePreserving Neg.neg (volume : Measure (Disp Λ)) volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self (volume : Measure (Disp Λ))⟩
  exact hs.prod hz

lemma draw_neg_domain (Λ : Region) :
    IsAddFundamentalDomain (drawGauge Λ).range (Neg.neg '' fullDomain Λ) (fullAmbient Λ) := by
  apply IsAddFundamentalDomain.mk'
    (measurableEmbedding_neg.measurableSet_image' (MeasurableSet.univ.prod
      (cell_measurable Λ))).nullMeasurableSet
  intro p
  have he (m : (drawGauge Λ).range) :
      m +ᵥ p ∈ Neg.neg '' fullDomain Λ ↔ (-m) +ᵥ (-p) ∈ fullDomain Λ := by
    change (∃ q ∈ fullDomain Λ, -q = m.val + p) ↔ -m.val + -p ∈ fullDomain Λ
    simp [neg_eq_iff_eq_neg,add_comm]
  let k : SiteShift Λ := fun i => (-⌊((-p).2 i).1⌋,-⌊((-p).2 i).2⌋)
  refine ⟨-(drawGauge Λ).rangeRestrict k,(he _).mpr ?_,?_⟩
  · rw [neg_neg]
    exact (lift_iff Λ (-p) k).mpr rfl
  · intro m hm
    have h := (he m).mp hm
    obtain ⟨r,hr⟩ := AddMonoidHom.mem_range.mp (-m).property
    have he' : r = k := (lift_iff Λ (-p) r).mp (by rw [hr]; exact h)
    apply neg_injective
    rw [neg_neg]
    exact Subtype.ext (hr.symm.trans (congrArg (drawGauge Λ) he'))

theorem draw_inversion (f : Draw Λ → ℝ)
    (hf : ∀ m p, f (drawGauge Λ m + p) = f p) :
    (∫ p, f (-p) ∂ref Λ) = ∫ p, f p ∂ref Λ := by
  let _ : Countable (drawGauge Λ).range := Set.countable_range (drawGauge Λ)
  have hi (g : (drawGauge Λ).range) (p : Draw Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val+p) = _
    rw [← hm,hf]
  rw [ref_restrict, (draw_domain Λ).setIntegral_eq (draw_neg_domain Λ) hi]
  exact ((draw_neg_ambient Λ).setIntegral_image_emb measurableEmbedding_neg f (fullDomain Λ)).symm

lemma ref_law : CellLaw (ref Λ) (drawGauge Λ).range :=
  ⟨fun f h => move_integral f (fun m => h _ ⟨m,rfl⟩),
   fun f h => move_integrable f (fun m => h _ ⟨m,rfl⟩),
   fun f h => draw_inversion Λ f (fun m => h _ ⟨m,rfl⟩)⟩

end Melting
