import Melting.Upper.Angular
import Melting.Upper.Transfer

noncomputable section
open Orientation Real
namespace Melting
open Upper

/-- Assemble the two upper estimates with a shared threshold. -/
theorem u_of_blocks (pin : BlockComparison) (smooth : SmoothedBounds) : U := by
  intro K₀ h₀
  obtain ⟨L,hL,γ,hγ,h⟩ := smooth K₀ h₀
  obtain ⟨M,hM,hpin⟩ := pin L hL
  refine ⟨min γ 2 / (1+M),by positivity,?_⟩
  intro K hk hu β hb hb' δ hd
  have hsmall : β*M ≤ min γ 2 := by
    linarith only [hb,(le_div_iff₀ (by positivity)).mp hb']
  have ht := hpin γ K β hγ hk hb hsmall δ hd
  obtain ⟨hp,ha⟩ := h K hk hu
  constructor
  · intro v hv
    obtain ⟨c,hc,m₀,he⟩ := hp v hv
    refine transfer_exp (m₀ := max 2 m₀) hL hd.1
      (fun Λ x y => gibbs_bounded (div_pos hk hb) hb Λ (position v x y)
        (fun _ => abs_cos_le_one _)) (by norm_num : (0:ℝ) < 1/8)
      (show 0 < 7*c by positivity) ?_
    intro Λ x y hxy m hm hh
    obtain ⟨h2,h3⟩ := max_le_iff.mp hh
    apply ((ht Λ x y hxy m hm h2).1 v hv).trans
    rw [show -(7*c)*(m:ℝ) = -7*(c*m) by ring]
    exact (he m h3).bound
  · intro α hα
    obtain ⟨C,t,hC,ht',m₀,he⟩ := (ha α hα).decay hL hα
    refine transfer_pow (m₀ := max 2 m₀) hL hd.1
      (fun Λ x y => gibbs_bounded (div_pos hk hb) hb Λ
        (fun s => cos (α * (omega x s - omega y s))) (fun _ => abs_cos_le_one _))
      hC ht' (le_trans (by decide : 1 ≤ (2:ℕ)) (le_max_left _ _)) ?_
    intro Λ x y hxy m hm hh
    obtain ⟨h2,h3⟩ := max_le_iff.mp hh
    exact ((ht Λ x y hxy m hm h2).2 α).trans (he m h3)

end Melting
