import Melting.Finite
import Melting.Mask
import Melting.Blocks

noncomputable section
open Orientation MeasureTheory Real
namespace Melting

variable {Λ : Region}
def integerRow (Λ : Region) (i : ↥(free Λ)) : Draw Λ →+ ℝ where
  toFun z := z.1.2 i
  map_zero' := by simp
  map_add' := by intros; simp

lemma turns_rows (Λ : Region) : Rows (drawGauge Λ).range (integerRow Λ) := by
  constructor
  · intro i
    exact (measurable_of_countable (fun t : Turns Λ => (t i : ℝ))).comp measurable_fst.snd
  · rintro i _ ⟨m,rfl⟩
    change ((0:ℤ) : ℝ) = 0; simp

lemma mask_eq (z : Draw Λ) :
    squares Finset.univ (integerRow Λ) z = 0 ↔ z.1.2 = 0 := by
  unfold squares
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [integerRow,funext_iff]

def zeroSlice (Λ : Region) : Set (Discrete Λ) := {m | m.2 = 0}

lemma embedding_measure (Λ : Region) :
    MeasurePreserving (embedSample Λ) (reference Λ)
      ((ref Λ).restrict (zeroSlice Λ ×ˢ Set.univ)) := by
  have hm : MeasurePreserving (fun z : Slip Λ => (z,(0 : Turns Λ))) Measure.count
      (Measure.count.restrict (zeroSlice Λ)) := by
    refine ⟨measurable_of_countable _,?_⟩
    apply Measure.ext_of_singleton
    rintro ⟨m,n⟩
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      Measure.restrict_apply (measurableSet_singleton _)]
    by_cases hn : n = 0
    · subst n
      have he : (fun z : Slip Λ => (z,(0 : Turns Λ))) ⁻¹' {(m,0)} = {m} := by ext; simp
      rw [he,Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr
        (show (m,(0 : Turns Λ)) ∈ zeroSlice Λ from rfl))]
      simp
    · have he : (fun z : Slip Λ => (z,(0 : Turns Λ))) ⁻¹' {(m,n)} = ∅ := by
        ext; simp [Ne.symm hn]
      rw [he,Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr
        (show (m,n) ∉ zeroSlice Λ from hn))]
      simp
  rw [ref,← Measure.restrict_prod_eq_prod_univ]
  exact hm.prod (MeasurePreserving.id (volume.restrict (cell Λ)))

lemma mask_integral (f : Draw Λ → ℝ) :
    (∫ z, f z * mask (squares Finset.univ (integerRow Λ)) z ∂ref Λ) =
      ∫ z, f (embedSample Λ z) ∂reference Λ := by
  have hs : MeasurableSet (zeroSlice Λ ×ˢ (Set.univ : Set (Disp Λ))) :=
    (Set.to_countable _).measurableSet.prod MeasurableSet.univ
  have he : MeasurableEmbedding (embedSample Λ) := by
    apply MeasurableEmbedding.of_measurable_inverse (embedding_measure Λ).measurable _
      (g := forgetTurns Λ) (measurable_fst.fst.prodMk measurable_snd) (fun _ => rfl)
    have hr : Set.range (embedSample Λ) = zeroSlice Λ ×ˢ Set.univ := by
      ext z
      exact ⟨fun ⟨x,hx⟩ => hx ▸ ⟨rfl,Set.mem_univ _⟩,
        fun hz => ⟨forgetTurns Λ z,Prod.ext (Prod.ext rfl hz.1.symm) rfl⟩⟩
    rwa [hr]
  rw [(embedding_measure Λ).integral_comp he,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with z
  simp only [mask,mask_eq]
  by_cases hz : z.1.2 = 0 <;> simp [Set.indicator,zeroSlice,hz]

theorem pin_turns (hΛ : IsBox Λ) {w E β : ℝ} (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (F : Plane Λ →ₗ[ℝ] ℝ) : fullMean w E β F ≤ zeroMean w E β F := by
  have hq := (encoding Λ).law (fullRows Λ w E) (t := β) (full_int hΛ hw hE hb)
  have hq₀ := (encoding₀ Λ).law (fullRows Λ w E) (t := β) (zero_int Λ hw hE hb)
  have hp := pin_rows (ref_law Λ) hq ((encoding Λ).character F) (turns_rows Λ) Finset.univ
  unfold Improves at hp
  simp_rw [mul_right_comm (gauss _ _) (mask _ _) (wave _ _),mask_integral] at hp
  unfold fullMean zeroMean mean
  rw [div_le_div_iff₀ (gauss_pos hq) (gauss_pos hq₀)]
  rw [mul_comm (∫ _ : Sample Λ, _ ∂reference Λ)]
  exact hp

theorem pinning : Pinning := by
  intro w E β hw hE hb Λ hΛ x y
  constructor
  · have h := pin_turns hΛ hw hE hb (angular Λ p x y)
    rw [full_eq hw hE _ _ (theta x y) (angular_eq p x y),
        zero_eq hw hE hb _ (fun z => cos (p*(omega x z - omega y z))) (angular_zero p x y)] at h
    exact h
  · intro v hv
    obtain ⟨F,he⟩ := position_eq (Λ := Λ) x y hv.1
    have h := pin_turns hΛ hw hE hb F
    rw [full_eq hw hE _ F (pos v x y) he,
        zero_eq hw hE hb _ (position v x y) (position_zero he)] at h
    exact h

theorem comparisons : Comparisons := ⟨finiteComparison,pinning,pathLower⟩

end Melting
