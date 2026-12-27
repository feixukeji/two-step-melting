import Melting.Coordinates

noncomputable section
open Orientation MeasureTheory Real
namespace Melting

variable {w E β : ℝ} {Λ : Region}

lemma full_int (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    Integrable (gauss (rawQ Λ w E β)) (ref Λ) := by
  rw [gauss_full hw hE]; exact integrable_ρ hΛ hw hE hb

lemma zero_int (Λ : Region) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    Integrable (gauss (rawQ₀ Λ w E β)) (reference Λ) := by
  rw [gauss_zero hw hE hb]; exact integrable_density Λ 0 0 0 (admissible_quadratic hw) hb

def fullMean (w E β : ℝ) (F : Plane Λ →ₗ[ℝ] ℝ) :=
  mean (ref Λ) (rawQ Λ w E β) ((encoding Λ).row F)
def zeroMean (w E β : ℝ) (F : Plane Λ →ₗ[ℝ] ℝ) :=
  mean (reference Λ) (rawQ₀ Λ w E β) ((encoding₀ Λ).row F)

lemma full_eq (hw : 0 < w) (hE : 0 < E) (β : ℝ) (F : Plane Λ →ₗ[ℝ] ℝ) (f : Config → ℝ)
    (he : ∀ z, cos ((encoding Λ).row F z) = f (draw Λ 0 z)) :
    fullMean w E β F = expect Λ w E β f := by
  unfold fullMean mean; rw [gauss_full hw hE]; simp_rw [he]; rfl

lemma zero_eq (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (F : Plane Λ →ₗ[ℝ] ℝ) (f : State → ℝ)
    (he : ∀ z, cos ((encoding₀ Λ).row F z) = f (fill Λ 0 z)) :
    zeroMean w E β F = gibbs Λ (quadratic w) β f := by
  unfold zeroMean mean; rw [gauss_zero hw hE hb]; simp_rw [he]; rfl

lemma position_zero {x y : T} {v : V} {F : Plane Λ →ₗ[ℝ] ℝ}
    (he : ∀ z, cos ((encoding Λ).row F z) = pos v x y (draw Λ 0 z)) (z : Sample Λ) :
    cos ((encoding₀ Λ).row F z) = position v x y (fill Λ 0 z) := by
  have h := he (embedSample Λ z)
  rw [sample_embed] at h; exact h

lemma full_comparison (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E)
    (F : Plane Λ →ₗ[ℝ] ℝ) (f : Config → ℝ)
    (he : ∀ z, cos ((encoding Λ).row F z) = f (draw Λ 0 z)) :
    (∀ t, 0 < t → 0 < expect Λ w E t f) ∧
      MonotoneOn (fun t => expect Λ w E t f) (Set.Ioi 0) := by
  have hi := fun t (ht : 0 < t) => full_int hΛ hw hE ht
  constructor
  · intro t ht
    rw [← full_eq hw hE t F f he]
    exact (encoding Λ).positive _ F (ref_law Λ) (full_injective hΛ hw hE) hi ht
  · intro s hs t ht hst
    dsimp only
    rw [← full_eq hw hE s F f he,← full_eq hw hE t F f he]
    exact (encoding Λ).monotone (fullRows Λ w E) F (ref_law Λ) s t hst (hi s hs) (hi t ht)

lemma zero_comparison (hΛ : IsBox Λ) (hw : 0 < w)
    (F : Plane Λ →ₗ[ℝ] ℝ) (f : State → ℝ)
    (he : ∀ z, cos ((encoding₀ Λ).row F z) = f (fill Λ 0 z)) :
    (∀ t, 0 < t → 0 < gibbs Λ (quadratic w) t f) ∧
      MonotoneOn (fun t => gibbs Λ (quadratic w) t f) (Set.Ioi 0) := by
  have hi := fun t (ht : 0 < t) => zero_int Λ hw one_pos ht
  constructor
  · intro t ht
    rw [← zero_eq hw one_pos ht F f he]
    exact (encoding₀ Λ).positive _ F (reference_law Λ) (full_injective hΛ hw one_pos) hi ht
  · intro s hs t ht hst
    dsimp only
    rw [← zero_eq hw one_pos hs F f he,← zero_eq hw one_pos ht F f he]
    exact (encoding₀ Λ).monotone (fullRows Λ w 1) F (reference_law Λ) s t hst (hi s hs) (hi t ht)

theorem finiteComparison : FiniteComparison := by
  constructor
  · intro w E hw hE
    constructor
    · intro Λ hΛ x y
      exact full_comparison hΛ hw hE (angular Λ p x y) (theta x y) (angular_eq _ _ _)
    · intro v hv Λ hΛ x y
      obtain ⟨F,he⟩ := position_eq (Λ := Λ) x y hv.1
      exact full_comparison hΛ hw hE F (pos v x y) he
  · intro w hw
    constructor
    · intro α Λ hΛ x y
      exact zero_comparison hΛ hw (angular Λ α x y)
        (fun z => cos (α * (omega x z - omega y z))) (angular_zero _ _ _)
    · intro v hv Λ hΛ x y
      obtain ⟨F,he⟩ := position_eq (Λ := Λ) x y hv.1
      exact zero_comparison hΛ hw F (position v x y) (position_zero he)

end Melting
