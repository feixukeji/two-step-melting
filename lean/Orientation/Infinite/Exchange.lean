import Orientation.Infinite.Kernel

/-! Swap the block inside Λ with an independent reference sample. Before
restricting to the cells, the swap is a composition of additive shears and
negation. Restriction works because the swap preserves the product domain. -/
noncomputable section
open MeasureTheory Filter
namespace Orientation.Infinite

def cut (Λ : Region) (s : State) : Sample Λ := (fun e => s.2 e,fun x => s.1 x)

lemma cont_cut (Λ : Region) : Continuous (cut Λ) := by unfold cut; fun_prop

lemma fill_self (Λ : Region) (s : State) : fill Λ s (cut Λ s) = s := by
  ext <;> simp [fill,cut]

lemma cut_fill (Λ : Region) (s : State) (p : Sample Λ) : cut Λ (fill Λ s p) = p := by
  ext <;> simp [cut,fill]

variable {Λ Δ : Region}

lemma edge_sub (h : Λ ⊆ Δ) : edges Λ ⊆ edges Δ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h
lemma face_sub (h : Λ ⊆ Δ) : faces Λ ⊆ faces Δ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

lemma cut_sub (h : Λ ⊆ Δ) (s y : State) :
    cut Λ (fill Δ s (cut Δ y)) = cut Λ y := by
  apply Prod.ext
  · funext e; simp [cut,fill,edge_sub h e.property]
  · funext x; simp [cut,fill,h x.property]

lemma fill_sub (h : Λ ⊆ Δ) (s : State) (p : Sample Δ) (q : Sample Λ) :
    fill Δ s (cut Δ (fill Λ (fill Δ s p) q)) = fill Λ (fill Δ s p) q := by
  apply Prod.ext
  · funext x
    by_cases hx : x ∈ Δ
    · simp [cut,fill,hx]
    · simp [cut,fill,hx,mt (@h x) hx]
  · funext e
    by_cases he : e ∈ edges Δ
    · simp [cut,fill,he]
    · simp [cut,fill,he,mt (@edge_sub Λ Δ h e) he]

def exchange (z : Sample Δ × Sample Λ) : Sample Δ × Sample Λ :=
  (cut Δ (fill Λ (fill Δ 0 z.1) z.2),cut Λ (fill Δ 0 z.1))

lemma exchange_twice (h : Λ ⊆ Δ) (z : Sample Δ × Sample Λ) :
    exchange (exchange z) = z := by
  simp only [exchange,fill_sub h,fill_fill,fill_self,cut_fill]

lemma exchange_mem (h : Λ ⊆ Δ) (z : Sample Δ × Sample Λ)
    (hz : z ∈ domain Δ ×ˢ domain Λ) : exchange z ∈ domain Δ ×ˢ domain Λ := by
  refine ⟨⟨Set.mem_univ _,fun i => ?_⟩,⟨Set.mem_univ _,fun i => ?_⟩⟩
  · by_cases hi : i.val ∈ Λ
    · simpa only [exchange,cut,fill,hi,↓reduceDIte] using hz.2.2 ⟨i.val,hi⟩
    · simpa only [exchange,cut,fill,hi,i.property,↓reduceDIte] using hz.1.2 i
  · simpa only [exchange,cut,fill,h i.property,↓reduceDIte] using hz.1.2 ⟨i.val,h i.property⟩

private instance ambient_left (D : Region) : (ambient D).IsAddLeftInvariant := by
  unfold ambient
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  apply Measure.prod.instIsAddLeftInvariant

lemma shear {f : Sample Δ → Sample Λ} (hf : Continuous f) :
    MeasurePreserving (fun z : Sample Δ × Sample Λ => (z.1,f z.1 + z.2))
      ((ambient Δ).prod (ambient Λ)) ((ambient Δ).prod (ambient Λ)) :=
  (MeasurePreserving.id (ambient Δ)).skew_product (g := fun x y => f x + y)
    ((hf.comp continuous_fst).add continuous_snd).measurable
    (.of_forall fun x => (measurePreserving_add_left (ambient Λ) (f x)).map_eq)

def part (Λ : Region) (p : Sample Δ) := cut Λ (fill Δ 0 p)
lemma cont_part (D E : Region) : Continuous (part D (Δ := E)) :=
  (cont_cut D).comp ((cont_fill E).comp (continuous_const.prodMk continuous_id))

lemma replace_eq (p : Sample Δ) (r : Sample Λ) :
    part Δ (-(part Λ p) + r) + p = cut Δ (fill Λ (fill Δ 0 p) r) := by
  apply Prod.ext
  · funext e
    by_cases he : e.val ∈ edges Λ <;> simp [part,fill,cut,he,add_right_comm]
  · funext x
    by_cases hx : x.val ∈ Λ <;> simp [part,fill,cut,hx,add_right_comm]

lemma exchange_ambient (h : Λ ⊆ Δ) :
    MeasurePreserving exchange ((ambient Δ).prod (ambient Λ)) ((ambient Δ).prod (ambient Λ)) := by
  have hs := shear (cont_part Λ Δ).neg
  have ht := Measure.measurePreserving_swap.comp ((shear (cont_part Δ Λ)).comp Measure.measurePreserving_swap)
  have hn := (MeasurePreserving.id (ambient Δ)).prod (neg_ambient Λ)
  have H := (shear (cont_part Λ Δ)).comp (hn.comp (ht.comp hs))
  have he (p : Sample Δ) (r : Sample Λ) :
      part Λ (cut Δ (fill Λ (fill Δ 0 p) r)) = r := by
    rw [part,fill_sub h,cut_fill]
  simp only [Function.comp_def,Prod.swap_prod_mk,Pi.neg_apply,Prod.map_apply,id_eq,
    replace_eq,he] at H
  convert H using 1
  funext z
  simp [exchange,part]

theorem exchange_ref (h : Λ ⊆ Δ) :
    MeasurePreserving exchange ((reference Δ).prod (reference Λ))
      ((reference Δ).prod (reference Λ)) := by
  have hm := exchange_ambient h
  refine ⟨hm.measurable,?_⟩
  have he : exchange ⁻¹' (domain Δ ×ˢ domain Λ) = domain Δ ×ˢ domain Λ := by
    ext z
    exact ⟨fun hz => exchange_twice h z ▸ exchange_mem h (exchange z) hz,exchange_mem h z⟩
  have hd : MeasurableSet (domain Δ ×ˢ domain Λ) :=
    (MeasurableSet.univ.prod (cell_measurable Δ)).prod
      (MeasurableSet.univ.prod (cell_measurable Λ))
  rw [reference_restrict,reference_restrict,Measure.prod_restrict,← he,
    ← Measure.restrict_map hm.measurable hd,hm.map_eq,he]

end Orientation.Infinite
