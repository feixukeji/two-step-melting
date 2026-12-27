import Melting.Lower.Modular
import Melting.Path

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

variable {Λ : Region}

private lemma side_sum (S : Finset Edge) (k : Face → ℝ)
    (h : ∀ f, f ∉ faces Λ → k f = 0) (u : Edge → Face)
    (hu : ∀ e e', e.2 = e'.2 → u e = u e' → e = e') :
    ∑ e ∈ S, k (u e) ^ 2 ≤ 3 * ∑ f ∈ faces Λ, k f ^ 2 := by
  let D := S.filter fun e => u e ∈ faces Λ
  let p : Edge → Face × Fin 3 := fun e => (u e,e.2)
  have hi : Function.Injective p := by
    intro a b he
    exact hu _ _ (Prod.mk.inj he).2 (Prod.mk.inj he).1
  have hs : D.image p ⊆ faces Λ ×ˢ univ := image_subset_iff.mpr fun e he =>
    mem_product.mpr ⟨(mem_filter.mp he).2,mem_univ _⟩
  rw [← sum_subset (show D ⊆ S from filter_subset _ _) (fun e he hh => by
    simp [h _ (fun hn => hh (mem_filter.mpr ⟨he,hn⟩))])]
  change ∑ e ∈ D, (fun i : Face × Fin 3 => k i.1 ^ 2) (p e) ≤ _
  apply le_trans (b := ∑ i ∈ D.image p, k i.1 ^ 2)
  · rw [sum_image hi.injOn]
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans_eq
  rw [sum_product]
  simp [mul_sum]

lemma dual_cost (S : Finset Edge) (k : Face → ℝ)
    (h : ∀ f, f ∉ faces Λ → k f = 0) :
    ∑ e ∈ S, dualScalar k e ^ 2 ≤ 12 * ∑ f ∈ faces Λ, k f ^ 2 := by
  have hl := side_sum S k h leftFace (by
    rintro ⟨x,i⟩ ⟨y,j⟩ rfl' he
    change i = j at rfl'
    subst j
    fin_cases i <;> simp [leftFace] at he ⊢ <;> exact he)
  have hr := side_sum S k h rightFace (by
    rintro ⟨x,i⟩ ⟨y,j⟩ rfl' he
    change i = j at rfl'
    subst j
    fin_cases i <;> simp [rightFace] at he ⊢ <;> exact he)
  have he (e : Edge) : dualScalar k e ^ 2 ≤ 2 * (k (leftFace e)^2 + k (rightFace e)^2) := by
    unfold dualScalar
    nlinarith [sq_nonneg (k (leftFace e)+k (rightFace e))]
  apply (sum_le_sum (fun e _ => he e)).trans
  rw [← mul_sum,sum_add_distrib]
  linarith

variable [d₀ : Regime] {l : Edge →₀ ℤ} {x y : T}
theorem hex_modular (hl : Routes x y l) (k : Face → ℝ)
    (h : ∀ f, f ∉ faces Λ → k f = 0) {A : ℝ}
    (ha : ∑ f ∈ faces Λ, k f ^ 2 ≤ A * log (2 + radius x y))
    {ψ : Face → ℝ} (hψ : ∀ e, (l e:ℝ) - projection l e = dualScalar ψ e) :
    Nonempty (Modular 0 (fun f => k f - 2*π*ψ f)
      ((24*A + 2*(2*π)^2*128) * log (2 + radius x y))) := by
  let v (e : Edge) := dualScalar k e + 2*π*projection l e
  refine ⟨⟨0,v,?_,?_,fun _ _ => rfl,?_⟩⟩
  · intro e
    rw [dual_eq]
    simpa using Orientation.Joint.reciprocal_zero
  · intro e
    refine ⟨-l e,?_⟩
    have he := hψ e
    simp only [second,dualScalar,v,dual_eq,Pi.zero_apply,sub_self,dot,Prod.fst_zero,
      Prod.snd_zero,zero_mul,Int.cast_neg] at he ⊢
    linear_combination (2*π)*he
  · intro S
    have he (e : Edge) : edgeCost 0 v e ≤ 2 * dualScalar k e^2 + 2*(2*π)^2 * projection l e ^ 2 := by
      simp only [edgeCost,Pi.zero_apply,show Orientation.sq 0 = 0 by simp,zero_add,v]
      linarith only [sq_nonneg (dualScalar k e - 2*π*projection l e)]
    apply (sum_le_sum fun e _ => he e).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    have ht := (partial_sq (projection l) S).trans (projection_bound hl)
    linarith only [dual_cost S k h,ha,mul_le_mul_of_nonneg_left ht (sq_nonneg (2*π))]
end Melting.Lower
