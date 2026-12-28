import Melting.Fine.Strain.Minimum

noncomputable section
open Orientation Real Filter
open scoped Topology
namespace Melting.Fine.Strain

lemma second_upper {f : ℝ → ℝ} (hc : ContDiff ℝ 2 f) {C : ℝ}
    (h : ∀ᶠ s in 𝓝 0, f s ≤ f 0 + C*s^2) :
    deriv (deriv f) 0 ≤ 2*C := by
  let g := fun s : ℝ => f 0 + C*s^2 - f s
  have hm : IsLocalMin g 0 := by
    filter_upwards [h] with s hs
    simp [g,sub_nonneg,hs]
  have hd := hc.differentiable (by norm_num)
  have ht : deriv g = fun s => 2*C*s - deriv f s := by
    funext s
    have hh := ((((hasDerivAt_id' s).pow 2).const_mul C).const_add (f 0)).sub
      (hd s).hasDerivAt
    erw [hh.deriv]
    norm_num; ring
  have hp := second_min (f := g) (by unfold g; fun_prop) hm
  have hf := hc.differentiable_deriv_two
  rw [ht] at hp
  erw [(((hasDerivAt_id' (0 : ℝ)).const_mul (2*C)).sub (hf 0).hasDerivAt).deriv] at hp
  linarith

lemma log_bound {x t : ℝ} (ht : t ≤ 1/2) (h : 1-t ≤ x) (hu : x ≤ 1) : -log x ≤ 2*t := by
  have hx : 0 < x := by linarith
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hh
  apply hh.trans
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hx]
  have hn : 0 ≤ t := by linarith
  nlinarith

variable {w β : ℝ}

lemma regular (hw : 0 < w) (hb : 0 < β) {Λ : Region} (hn : Λ.Nonempty)
    (F : Orientation.Strain) : ContDiff ℝ 2 (freeEnergy Λ (quadratic w) β F) :=
  (hessian Λ F (admissible_quadratic hw) hb hn).1

lemma second_bounds (hw : 0 < w) (hb : 0 < β) {Λ : Region} (hn : Λ.Nonempty)
    (F : Orientation.Strain) {C : ℝ}
    (h : ∀ s, 1-C*s^2 ≤ mass Λ (quadratic w) β F s 0 / mass Λ (quadratic w) β F 0 0) :
    0 ≤ response w β F Λ ∧ response w β F Λ ≤ 4*C/(β * Λ.card) := by
  have hN : (0:ℝ) < Λ.card := by exact_mod_cast Finset.card_pos.mpr hn
  have hp := admissible_quadratic hw
  have hZ (t) : 0 < Z Λ (quadratic w) β F t := mul_pos (by positivity)
    (mass_pos Λ F t 0 hp hb (vacuum_allowed hp))
  have hc := regular hw hb hn F
  constructor
  · apply second_min hc.continuous
    filter_upwards with t
    unfold freeEnergy
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply neg_le_neg
    exact log_le_log (hZ t) (mul_le_mul_of_nonneg_left (mass_le hw hb Λ F t) (by positivity))
  · rw [show 4*C/(β*Λ.card) = 2*(2*C/(β*Λ.card)) by ring]
    apply second_upper hc
    have he : ∀ᶠ t : ℝ in 𝓝 0, C*t^2 < 1/2 :=
      (show Continuous (fun t : ℝ => C*t^2) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by norm_num))
    filter_upwards [he] with t ht
    have hh := log_bound ht.le (h t) ((div_le_one
      (mass_pos Λ F 0 0 hp hb (vacuum_allowed hp))).mpr (mass_le hw hb Λ F t))
    have hz : Z Λ (quadratic w) β F t / Z Λ (quadratic w) β F 0 =
        mass Λ (quadratic w) β F t 0 / mass Λ (quadratic w) β F 0 0 :=
      mul_div_mul_left _ _ (by positivity)
    rw [← hz,log_div (hZ t).ne' (hZ 0).ne'] at hh
    unfold freeEnergy
    rw [div_mul_eq_mul_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)

end Melting.Fine.Strain
