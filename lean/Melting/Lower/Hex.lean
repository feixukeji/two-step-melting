import Melting.Lower.Scalar
import Melting.Lower.DualCost

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open scoped RealInnerProductSpace

def hexRate (t w β : ℝ) :=
  chargeCost t * (24 * gradCost w + 2 * (2*π)^2 * 128) + gradCost w / (2*β)

lemma chargeCost_pos (t : ℝ) : 0 < chargeCost t := by unfold chargeCost; positivity

variable [d₀ : Regime] {Λ : Region} {n : ℕ} {w E β t : ℝ}

theorem hex_lower (hm : d₀.scalar = true) (h : Cold n t w E β) (hΛ : IsBox Λ) (x y : T) :
    exp (-(hexRate t w β * log (2+radius x y))) ≤ Gθ w E β Λ x y := by
  obtain ⟨l,hl⟩ := routes_exist x y
  obtain ⟨ψ,hψ⟩ := projection_dual l
  obtain ⟨v,hv,he⟩ := projection_source Λ h.slip hl (edges (zone Λ))
  have hb := h.positive
  obtain ⟨hs,hk⟩ := hex_norm hb v
  obtain ⟨A⟩ := hex_modular hl (hexK v) (Λ := Λ)
    (fun f hf => by simp [hexK,hf]) (hk.trans hv) hψ
  apply le_trans _ ((cf hΛ h (hexS β v) A).trans_eq ?_)
  · rw [exp_le_exp,neg_le_neg_iff,hexRate]
    apply (add_le_add_right (hs.trans (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ 2*β))) _).trans_eq
    ring
  · unfold Gθ expect
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with a
    congr 1
    change cos (observable _ _ _ _ _ _ (z a)) = theta x y (z a)
    rw [scalar_obs hm h.slip hb,← he,plane_B,plane_S,theta,Ω]
    exact (angular_path (draw_active a).2.2 (draw_active a).2.1 hl hψ).symm

theorem hex_pow (hm : d₀.scalar = true) (h : Cold n t w E β) (δ : ℝ) :
    PowLower (Bulk δ) (Gθ w E β) := by
  have hb := h.positive
  have hg := gradCost_pos h.slip
  have ht := chargeCost_pos t
  refine ⟨1,hexRate t w β,one_pos,by unfold hexRate; positivity,?_⟩
  intro Λ x y hxy
  have hr : 0 ≤ radius x y := sqrt_nonneg _
  rw [one_mul,rpow_def_of_pos (by positivity : 0 < 2+radius x y),mul_neg,mul_comm]
  exact hex_lower hm h hxy.1 x y
end Melting.Lower
