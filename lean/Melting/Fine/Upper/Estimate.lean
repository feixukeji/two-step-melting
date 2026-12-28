import Melting.Fine.Upper.Series

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Fine.Upper
variable {Λ : Region} {p a b : ℝ} {U : Edge → V} {g : Edge → ℝ}

def den (Λ : Region) (p a : ℝ) (U : Edge → V) := num Λ p a 0 U 0
lemma den_eq (Λ p a U j) : den Λ p a U j =
    wt (edges Λ) p j * damp a (phaseSum (edges Λ) (row U) j) := by
  simp [den,num,damp,shifted_zero]

structure SeriesBounds (Λ : Region) (p a : ℝ) (U F : Edge → V) : Prop where
  base : Summable (entry Λ (wt (edges Λ) p))
  shifted : Summable (entry Λ (Fine.Upper.shifted (edges Λ) p (2 • F)))
  den : Summable (entry Λ (Fine.Upper.den Λ p a U))
  positive : 0 < series Λ (wt (edges Λ) p)
  control : series Λ (Fine.Upper.shifted (edges Λ) p (2 • F)) ≤ series Λ (wt (edges Λ) p)

theorem estimate (hp : 9 ≤ p) (hu : activity p ≤ 1/131072)
    (ha : 1 ≤ a) (h : Local Λ (2*b-2*a) U g) {F : Edge → V} (H : SeriesBounds Λ p a U F) :
    series Λ (num Λ p a b U F) ≤
      2 * exp (p*normSq (edges Λ) F + 2*charge Λ p g + a - b) * series Λ (den Λ p a U) := by
  let E := edges Λ
  let Z := series Λ (wt E p)
  let C := charge Λ p g
  let D := series Λ (den Λ p a U)
  let d := 2*b-2*a
  have hz : 0 < Z := H.positive
  have hc := h.cost (activity_pos _).le hu
  have hd : Z ≤ exp C * D := by
    apply series_le (wt_nn _ _)
    intro J hj
    obtain ⟨I,hs,hi,hg⟩ := h.gas hp J hj
    apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => wt_nn _ _ _))
    apply (hg.finite ha).2.trans
    apply mul_le_mul (exp_monotone hc) _ (sum_nonneg fun _ _ =>
      mul_nonneg (wt_nn _ _ _) (damp_nn _ _)) (exp_nonneg _)
    simpa only [den_eq] using partial_le (f := den Λ p a U) (num_nn _ _ _ _ _ _) H.den hi
  have main : series Λ (num Λ p a b U F) ≤
      2 * exp (p*normSq E F + C + a - b) * Z := by
    apply series_le (num_nn _ _ _ _ _ _)
    intro J hj
    obtain ⟨I,hs,hi,hg⟩ := h.gas hp J hj
    apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => num_nn _ _ _ _ _ _ _))
    let f := fun j => wt E p j * cap d (phaseSum E (row U) j)
    let t := fun j => exp (2*p*normSq E F) * shifted E p (2 • F) j
    have hf (j) : 0 ≤ f j := mul_nonneg (wt_nn _ _ _) (cap_nn _ _)
    have ht (j) : 0 ≤ t j := mul_nonneg (exp_nonneg _) (shifted_nn _ _ _ _)
    have h₁ : (∑ j ∈ I, f j) ≤ exp C * (Z * (2*exp (-d))) := by
      apply (hg.finite ha).1.trans
      exact mul_le_mul (exp_monotone hc) (mul_le_mul_of_nonneg_right
        (partial_le (wt_nn _ _) H.base hi) (by positivity))
        (mul_nonneg (sum_nonneg fun _ _ => wt_nn _ _ _) (by positivity)) (by positivity)
    have h₂ : (∑ j ∈ I, t j) ≤ exp (2*p*normSq E F) * Z := by
      unfold t; rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((partial_le (shifted_nn _ _ _) H.shifted hi).trans
        H.control) (exp_nonneg _)
    have hh : (∑ j ∈ I, num Λ p a b U F j)^2 ≤ (∑ j ∈ I, f j) * ∑ j ∈ I, t j := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hf j) (fun j _ => ht j)
      intro j _
      rw [num,mul_pow,shifted_sq]
      apply le_trans (mul_le_mul_of_nonneg_left (damp_cap (by linarith : 0 < a) _ _)
        (mul_nonneg (mul_nonneg (exp_nonneg _) (wt_nn _ _ _)) (shifted_nn _ _ _ _)))
      exact le_of_eq (by unfold f t d E; ring)
    apply (sq_le_sq₀ (sum_nonneg fun _ _ => num_nn _ _ _ _ _ _ _) (by positivity)).mp
    apply hh.trans
    apply (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => ht _) (by positivity)).trans
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (activity_pos _).le)
      (sum_nonneg fun _ _ => sq_nonneg _)
    have he : exp C * (Z * (2*exp (-d))) * (exp (2*p*normSq E F)*Z) =
        2*exp (C-d+2*p*normSq E F)*Z^2 := by rw [exp_add,exp_sub,exp_neg]; ring
    rw [he,mul_pow,mul_pow,← exp_nat_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
      (exp_monotone (by unfold d; linarith)) (exp_nonneg _) (by norm_num)) (sq_nonneg _)
  refine main.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_)
  change _ = 2*exp (p*normSq E F+2*C+a-b)*D
  rw [← mul_assoc, mul_assoc (2:ℝ),← exp_add]
  ring_nf

end Melting.Fine.Upper
