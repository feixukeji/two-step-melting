import Melting.Infinite.Bounds
import Melting.Infinite.Tight

/-! The state is chosen before the bulk fraction, the pair and the character. -/
noncomputable section
open Orientation MeasureTheory
namespace Melting
open Melting.Infinite

theorem volume : Volume := by
  intro w E β hw hE hb δ _
  obtain ⟨μ,hμ,l,hl₀,hl,H⟩ := weak_exists hw hE hb
  obtain ⟨hg,hti⟩ := gibbs_limit hw hE hb hl H
  have ha := angular_limit (δ := δ) hw hE hb hl H
  have hx := position_limit (δ := δ) hw hE hb hl H
  refine ⟨μ.map canonical,hg,hti,fun h => broken_of_single ?_,?_,?_,?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (one_limit hw hE hb hl H h)
  · rintro ⟨ho,hv⟩
    exact ⟨ha.ordered ho,fun v h => (hx v).power (hv v h)⟩
  · rintro ⟨ho,hv⟩
    exact ⟨ha.power ho,fun v h => (hx v).expUpper (hv v h)⟩
  · rintro ⟨ho,hv⟩
    exact ⟨ha.expUpper ho,fun v h => (hx v).expUpper (hv v h)⟩

end Melting
