import Melting.Pinning

noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Hot

variable {Λ : Region} {w E β : ℝ}

def chargeRow (Λ : Region) (i : ↥(faces Λ) × Bool) : Plane Λ →ₗ[ℝ] ℝ where
  toFun z := if i.2 then (fieldQ Λ z i.1).1 else (fieldQ Λ z i.1).2
  map_add' := by intros; split <;> simp [*]
  map_smul' := by intros; split <;> simp [*]

def QRow (Λ : Region) (i : ↥(faces Λ) × Bool) := (encoding Λ).row (chargeRow Λ i)

lemma charge_rows (Λ : Region) : Rows (drawGauge Λ).range (QRow Λ) := by
  refine ⟨fun i => ((encoding Λ).character (chargeRow Λ i)).meas,?_⟩
  intro i m hm
  change chargeRow Λ i ((encoding Λ).val m) = 0
  rw [(encoding Λ).vanishes m hm,map_zero]

def costQ (z : Draw Λ) := squares Finset.univ (QRow Λ) z

lemma mask_iff (z : Draw Λ) :
    costQ z = 0 ↔ ∀ f ∈ faces Λ, Q (draw Λ 0 z) f = 0 := by
  have hQ (f) : fieldQ Λ ((encoding Λ).val z) f = lat (Q (draw Λ 0 z) f) := by
    change localQ (fieldB Λ ((encoding Λ).val z)) (fieldS Λ ((encoding Λ).val z)) f = _
    rw [coordinates_B,coordinates_S,localQ_eq]
  unfold costQ squares
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h f hf
    have h₁ := sq_eq_zero_iff.mp (h (⟨f,hf⟩,true) (Finset.mem_univ _))
    have h₂ := sq_eq_zero_iff.mp (h (⟨f,hf⟩,false) (Finset.mem_univ _))
    have h₃ : lat (Q (draw Λ 0 z) f) = 0 := (hQ f).symm.trans (Prod.ext h₁ h₂)
    have hh := cart_eq_zero h₃
    exact Prod.ext (by exact_mod_cast show ((Q (draw Λ 0 z) f).1 : ℝ) = 0 from congrArg Prod.fst hh)
      (by exact_mod_cast show ((Q (draw Λ 0 z) f).2 : ℝ) = 0 from congrArg Prod.snd hh)
  · rintro h ⟨⟨f,hf⟩,i⟩ _
    have he : fieldQ Λ ((encoding Λ).val z) f = 0 := by rw [hQ,h f hf,lat_zero]
    apply sq_eq_zero_iff.mpr
    change chargeRow Λ _ ((encoding Λ).val z) = 0
    cases i <;> simp [chargeRow,he]

def pinnedWeight (Λ : Region) (w E β : ℝ) (z : Draw Λ) :=
  ρ Λ w E β 0 z * mask costQ z

def pinned (Λ : Region) (w E β : ℝ) (f : Config → ℝ) :=
  (∫ z, pinnedWeight Λ w E β z * f (draw Λ 0 z) ∂ref Λ) /
    (∫ z, pinnedWeight Λ w E β z ∂ref Λ)

theorem pinned_normal (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    Integrable (pinnedWeight Λ w E β) (ref Λ) ∧
      0 < ∫ z, pinnedWeight Λ w E β z ∂ref Λ := by
  have hi : Integrable (pinnedWeight Λ w E β) (ref Λ) := by
    have hs : MeasurableSet {z : Draw Λ | costQ z = 0} :=
      measurableSet_eq_fun ((charge_rows Λ).measurable _) measurable_const
    convert (integrable_ρ hΛ hw hE hb).indicator hs using 1
    funext z; simp [pinnedWeight,mask,Set.indicator]
  refine ⟨hi,?_⟩
  apply (integral_pos_iff_support_of_nonneg (fun z => by
    unfold pinnedWeight ρ weight mask; split <;> positivity) hi).mpr
  apply lt_of_lt_of_le (b := ref Λ ({0} ×ˢ Set.univ))
  · simp [ref,Measure.prod_prod,volume_cell]
  apply measure_mono
  rintro ⟨m,u⟩ ⟨hm,_⟩
  change m = 0 at hm; subst m
  have he : costQ ((0,u) : Draw Λ) = 0 := by
    rw [mask_iff]
    intro f _
    have h₁ : (draw Λ 0 (0,u)).2 = 0 := by funext e; simp [draw]
    have h₂ : (draw Λ 0 (0,u)).1.2 = 0 := by funext e; simp [draw,fill]
    simp [Q,burgers,c,h₁,h₂,curl]
  simp [Function.mem_support,pinnedWeight,mask,he,ρ,weight,exp_ne_zero]

theorem pin_Q (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (F : Plane Λ →ₗ[ℝ] ℝ) (f : Config → ℝ)
    (he : ∀ z, cos ((encoding Λ).row F z) = f (draw Λ 0 z)) :
    expect Λ w E β f ≤ pinned Λ w E β f := by
  have hq := (encoding Λ).law (fullRows Λ w E) (t := β) (full_int hΛ hw hE hb)
  have hp := pin_rows (ref_law Λ) hq ((encoding Λ).character F) (charge_rows Λ) Finset.univ
  unfold Improves wave at hp
  change (∫ x, gauss (rawQ Λ w E β) x * cos ((encoding Λ).row F x) ∂ref Λ) *
    (∫ x, gauss (rawQ Λ w E β) x * mask costQ x ∂ref Λ) ≤
    (∫ x, gauss (rawQ Λ w E β) x ∂ref Λ) *
    ∫ x, gauss (rawQ Λ w E β) x * mask costQ x * cos ((encoding Λ).row F x) ∂ref Λ at hp
  simp_rw [gauss_full hw hE,he] at hp
  unfold expect pinned
  rw [div_le_div_iff₀ (massAt_pos hΛ hw hE hb) (pinned_normal hΛ hw hE hb).2,
    mul_comm _ (massAt Λ w E β 0)]
  exact hp

end Melting.Hot
