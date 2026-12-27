import Melting.FlowFourier
import Melting.HotCost
import Melting.Gamma

noncomputable section
open Orientation Real
namespace Melting.Hot

def BondComparison : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ w E β : ℝ, 0 < w → 0 < E → 0 < β →
  ∀ Λ, IsBox Λ → ∀ x y, 1 ≤ radius x y →
    let r := C * (β*(1+E))
    (∃ L : Mark Λ, L.D.card ≤ N ∧
      pinned Λ w E β (theta x y) ≤ normalizedFree Λ r L.F x y 0 (2*π)) ∧
    ∀ v, Wave v → pinned Λ w E β (pos v x y) ≤ normalizedFree Λ r 0 x y v 0

theorem liquid_of_bonds (h : BondComparison) : H := by
  obtain ⟨C,hC,N,h⟩ := h
  apply liquid_of_independent
  refine ⟨limitScale/C,div_pos scale_pos hC,?_⟩
  intro w E β hw hE hb ht δ _
  let r := C * (β*(1+E))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ limitScale := by
    unfold r; rw [mul_comm]; exact ((lt_div_iff₀ hC).mp ht).le
  constructor
  · refine ⟨N,?_⟩
    intro Λ x y hxy
    obtain ⟨L,hL,he⟩ := (h w E β hw hE hb Λ hxy.1 x y hxy.2.1).1
    have hka : WithPeriod 0 (2*π) := by
      exact ⟨⟨⟨0,by simp [dot]⟩,⟨0,by simp [dot]⟩⟩,1,by simp⟩
    exact ⟨r,L,dualVec,dualZ,dualVec_zero,dualZ_zero,hr,hr',hL,
      he.trans_eq (normalizedFree_eq hr (hr'.trans scale_le) L x y hka)⟩
  · intro v hv
    refine ⟨0,?_⟩
    intro Λ x y hxy
    have he := (h w E β hw hE hb Λ hxy.1 x y hxy.2.1).2 v hv
    have hka : WithPeriod v 0 := ⟨hv.1,0,by simp⟩
    exact ⟨r,blank Λ,dualVec,dualZ,dualVec_zero,dualZ_zero,hr,hr',le_rfl,
      he.trans_eq (normalizedFree_eq hr (hr'.trans scale_le) (blank Λ) x y hka)⟩

end Melting.Hot
