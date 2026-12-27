import Melting.Factor

/-! The liquid bound, uniformly in the slip cost. -/
noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Hot

variable {Λ : Region} {K w E β : ℝ} {x y : T} {v : V}

lemma invariant_test (f : Config → ℝ) {F : Plane Λ →ₗ[ℝ] ℝ}
    (he : ∀ z : Draw Λ, cos ((encoding Λ).row F z) = f (draw Λ 0 z)) :
    ∀ m : SiteShift Λ, ∀ z, f (draw Λ 0 (drawGauge Λ m+z)) = f (draw Λ 0 z) := by
  intro m z
  rw [← he,← he]
  change cos (F ((encoding Λ).val (drawGauge Λ m+z))) = cos (F ((encoding Λ).val z))
  rw [map_add,(encoding Λ).vanishes _ ⟨m,rfl⟩,zero_add]

namespace Template
variable (L : Template Λ K)

lemma projected_theta (x y : T) (t : Wind Λ → Wind Λ) (z : KSpace Λ × Extra Λ) :
    cos (test (L.mark x y).F x y 0 (2*π) (L.toEnsemble t z)) = theta x y (baseState z.1) := by
  let u := t z.2.1.2
  have he (i : T) : angleRow Λ i (L.proj (Y Λ (L.toEnsemble t z))) =
      Ω (baseState z.1) i + √3 * (((zeroExtend u i : ℤ) : ℝ) - zeroExtend z.2.2 i) := by
    rw [L.fiber_projection,pure_angle,correct_time]
    have hh : angleRow Λ i (fieldD (forgetKernel z.1)) = Ω (baseState z.1) i := by
      change angle (realBonds Λ _) (realTurns Λ _) i = _
      rw [fieldD_B,fieldD_S]; rfl
    rw [hh]
  have ht (i : T) : pointZ (L.toEnsemble t z).2 i = zeroExtend z.2.2 i := by
    rw [pointZ,toEnsemble,extend_pair]
  rw [mark_eval,he,he,ht,ht,theta]
  rw [← cos_add_int_mul_two_pi (p*(Ω (baseState z.1) x - Ω (baseState z.1) y))
    (zeroExtend u x - zeroExtend u y)]
  congr 1
  unfold p
  push_cast
  have hr : (√3 : ℝ) ≠ 0 := by positivity
  field_simp; ring

lemma projected_pos (v : V) (x y : T) (t : Wind Λ → Wind Λ) (z : KSpace Λ × Extra Λ) :
    cos (test 0 x y v 0 (L.toEnsemble t z)) = pos v x y (baseState z.1) := by
  have ht (i : T) : pointV (L.toEnsemble t z).2 i = u (baseState z.1).1 i := by
    rw [baseState,pair_disp,pointV,toEnsemble,extend_pair]; rfl
  simp only [test,insertion,ht,dot3,Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,zero_mul,
    add_zero,Finset.sum_const_zero,zero_add,pos,position]
  rw [mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]

theorem bound (hk : 0 < K) (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    {a : ℝ} (h : WithPeriod v a) (F : Edge → Offset) (f : Config → ℝ)
    (hf : ∀ m : SiteShift Λ, ∀ z, f (draw Λ 0 (drawGauge Λ m+z)) = f (draw Λ 0 z))
    (he : ∀ t : Wind Λ → Wind Λ, ∀ z, cos (test F x y v a (L.toEnsemble t z)) = f (baseState z.1)) :
    pinned Λ w E β f ≤ normalizedFree Λ (scale K * (β*(1+E))) F x y v a := by
  have hj := jac_pos Λ
  have ha := aux_mass hb Λ
  have hp := (pinned_normal hΛ hw hE hb).2
  have hn : 0 < ∫ z, gauss (fun u => L.penalty β E (Y Λ u)) z ∂vol Λ := by
    rw [L.pen_mass hΛ hw hE β]; exact mul_pos (mul_pos hj hp) ha
  have hi : Integrable (gauss fun u => L.penalty β E (Y Λ u)) (vol Λ) :=
    by_contra fun hni => hn.ne' (integral_undef hni)
  have hc : 0 < scale K * (β*(1+E)) := mul_pos (scale_pos hk) (by positivity)
  apply le_trans _ (raise_to_free (x := x) (y := y) hc (L.penalty β E)
    (L.penalty_nonneg hb hE) (L.penalty_bound hk hb hE) hi F h)
  rw [mean,L.pen_integral hΛ hw hE β f hf (fun z => cos (test F x y v a z)) he,
    L.pen_mass hΛ hw hE β,mul_div_mul_right _ _ ha.ne',mul_div_mul_left _ _ hj.ne']
  exact le_rfl

end Template

theorem bondComparison : BondComparison := by
  obtain ⟨K,hk,h⟩ := templates
  refine ⟨Template.scale K,Template.scale_pos hk,444,?_⟩
  intro w E β hw hE hb Λ hΛ x y _
  obtain ⟨L⟩ := h Λ
  constructor
  · have ha : WithPeriod 0 (2*π) := ⟨⟨⟨0,by simp [dot]⟩,⟨0,by simp [dot]⟩⟩,1,by simp⟩
    exact ⟨L.mark x y,L.mark_size x y,L.bound hk hΛ hw hE hb ha _ _
      (invariant_test (theta x y) (F := angular Λ p x y) (angular_eq _ _ _))
      (L.projected_theta x y)⟩
  · intro v hv
    obtain ⟨F,hF⟩ := position_eq (Λ := Λ) x y hv.1
    exact L.bound hk hΛ hw hE hb ⟨hv.1,0,by simp⟩ _ _ (invariant_test _ hF)
      (L.projected_pos v x y)

theorem liquid : H := liquid_of_bonds bondComparison

end Melting.Hot
