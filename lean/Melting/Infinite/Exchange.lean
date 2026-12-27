import Melting.Infinite.Tree

noncomputable section
open Orientation MeasureTheory
namespace Melting.Infinite

variable {Λ Δ : Region}

abbrev Pair (Δ Λ : Region) := Draw Δ × Draw Λ
def X (z : Pair Δ Λ) := put Δ z.1
def Y (z : Pair Δ Λ) := draw Λ (X z) z.2
def part (Λ : Region) (t : Draw Δ) := takeD Λ (put Δ t)
def changeD (hΔ : IsBox Δ) (r : Draw Λ) := takeD Δ (gaugeN (fixTree hΔ r) (put Λ r))
def diff (z : Pair Δ Λ) := -(part Λ z.1) + z.2
def swapD (hΔ : IsBox Δ) (z : Pair Δ Λ) : Pair Δ Λ :=
  let p := changeD hΔ (diff z) + z.1
  (p,part Λ p + -(diff z))

lemma Y_eq (h : Λ ⊆ Δ) (z : Pair Δ Λ) : Y z = X z + put Λ (diff z) :=
  draw_inc (z := X z) (fun x hx => forest_draw 0 z.1 x (h hx)) z.2

lemma swap_X (h : Λ ⊆ Δ) (hΔ : IsBox Δ) (z : Pair Δ Λ) :
    X (swapD hΔ z) = gaugeN (fixTree hΔ (diff z)) (Y z) := by
  rw [Y_eq h,ng_inc]
  change put Δ (changeD hΔ (diff z) + z.1) = _
  rw [map_add,changeD,corrected h,add_comm]; rfl

lemma swap_Y (h : Λ ⊆ Δ) (hΔ : IsBox Δ) (z : Pair Δ Λ) :
    Y (swapD hΔ z) = gaugeN (fixTree hΔ (diff z)) (X z) := by
  have hd : diff (swapD hΔ z) = -diff z := by simp [diff,swapD]
  rw [Y_eq h,hd,swap_X h hΔ,Y_eq h,map_neg,add_comm (X z),ng_inc]
  abel

private instance ambient_left (D : Region) : (fullAmbient D).IsAddLeftInvariant := by
  unfold fullAmbient
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  apply Measure.prod.instIsAddLeftInvariant

lemma shear {f : Draw Δ → Draw Λ} (hf : Measurable f) :
    MeasurePreserving (fun z : Pair Δ Λ => (z.1,f z.1 + z.2))
      ((fullAmbient Δ).prod (fullAmbient Λ)) ((fullAmbient Δ).prod (fullAmbient Λ)) :=
  (MeasurePreserving.id (fullAmbient Δ)).skew_product (g := fun x y => f x + y)
    ((hf.comp measurable_fst).add measurable_snd)
    (.of_forall fun x => (measurePreserving_add_left (fullAmbient Λ) (f x)).map_eq)

lemma swap_ambient (hΔ : IsBox Δ) :
    MeasurePreserving (swapD (Λ := Λ) hΔ) ((fullAmbient Δ).prod (fullAmbient Λ))
      ((fullAmbient Δ).prod (fullAmbient Λ)) := by
  have hp : Continuous (part (Δ := Δ) Λ) := (cont_take Λ).comp (cont_put Δ)
  have hc : Continuous (changeD (Λ := Λ) hΔ) := (cont_take Δ).comp
    (cont_ng.comp ((cont_fixTree hΔ).prodMk (cont_put Λ)))
  have hs := shear hp.neg.measurable
  have ht := Measure.measurePreserving_swap.comp ((shear hc.measurable).comp Measure.measurePreserving_swap)
  have hn := (MeasurePreserving.id (fullAmbient Δ)).prod (draw_neg_ambient Λ)
  exact (shear hp.measurable).comp (hn.comp (ht.comp hs))

def cells (z : Config) := ∀ x, z.1.1 x ∈ unitCell

lemma cell_iff (z : Pair Δ Λ) :
    z ∈ fullDomain Δ ×ˢ fullDomain Λ ↔ cells (X z) ∧ cells (Y z) := by
  have hx (h : z.1.2 ∈ cell Δ) : cells (X z) := by
    intro x
    by_cases hi : x ∈ Δ
    · simpa only [X,put,draw,fill,AddMonoidHom.coe_mk,ZeroHom.coe_mk,hi,↓reduceDIte] using h ⟨x,hi⟩
    · simp [X,put,draw,fill,hi,unitCell]
  constructor
  · intro hz
    refine ⟨hx hz.1.2,fun x => ?_⟩
    by_cases hi : x ∈ Λ
    · simpa only [Y,draw,fill,hi,↓reduceDIte] using hz.2.2 ⟨x,hi⟩
    · simpa only [Y,draw,fill,hi,↓reduceDIte] using hx hz.1.2 x
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨Set.mem_univ _,fun i => ?_⟩,⟨Set.mem_univ _,fun i => ?_⟩⟩
    · simpa [X,put,draw,fill,i.property] using h₁ i.val
    · simpa [Y,draw,fill,i.property] using h₂ i.val

theorem swap_ref (h : Λ ⊆ Δ) (hΔ : IsBox Δ) :
    MeasurePreserving (swapD hΔ) ((ref Δ).prod (ref Λ)) ((ref Δ).prod (ref Λ)) := by
  have hm := swap_ambient (Λ := Λ) hΔ
  refine ⟨hm.measurable,?_⟩
  have he : swapD hΔ ⁻¹' (fullDomain Δ ×ˢ fullDomain Λ) = fullDomain Δ ×ˢ fullDomain Λ := by
    ext z
    rw [Set.mem_preimage,cell_iff,cell_iff,swap_X h,swap_Y h,and_comm]
    rfl
  have hd : MeasurableSet (fullDomain Δ ×ˢ fullDomain Λ) :=
    (MeasurableSet.univ.prod (cell_measurable Δ)).prod
      (MeasurableSet.univ.prod (cell_measurable Λ))
  rw [ref_restrict,ref_restrict,Measure.prod_restrict,← he,
    ← Measure.restrict_map hm.measurable hd,hm.map_eq,he]

end Melting.Infinite
