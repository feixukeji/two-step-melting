import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A dominated integral of holomorphic functions. Only uniform bounds on
the functions are required, since the derivatives satisfy Cauchy estimates. -/
noncomputable section
open MeasureTheory Filter Metric
open scoped Topology
namespace Melting.Upper

theorem integral_holo {α : Type} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} {s : Set ℂ} {B : α → ℝ}
    (hs : IsOpen s) (hm : ∀ z, AEStronglyMeasurable (F z) μ)
    (hf : ∀ i, DifferentiableOn ℂ (fun z => F z i) s)
    (hb : Integrable B μ) (hu : ∀ z ∈ s, ∀ i, ‖F z i‖ ≤ B i) :
    DifferentiableOn ℂ (fun z => ∫ i, F z i ∂μ) s := by
  intro x hx
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hs x hx
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  let G := fun z i => deriv (fun w => F w i) z
  have hd (i : α) (z : ℂ) (hz : z ∈ s) : HasDerivAt (fun w => F w i) (G z i) z :=
    ((hf i).differentiableAt (hs.mem_nhds hz)).hasDerivAt
  have hmeas : AEStronglyMeasurable (G x) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
      (f := fun t i => t⁻¹ • (F (x+t) i - F x i))
      (fun t => ((hm (x+t)).sub (hm x)).const_smul t⁻¹) ?_
    exact Eventually.of_forall fun i => (hd i x hx).tendsto_slope_zero
  have hsub (z : ℂ) (hz : z ∈ ball x r) : closedBall z r ⊆ s := by
    intro y hy
    apply hball
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hy
    unfold r at hz hy
    linarith only [hz,hy,dist_triangle y z x]
  have hder (i : α) (z : ℂ) (hz : z ∈ ball x r) : ‖G z i‖ ≤ B i / r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · exact ⟨(hf i).mono (ball_subset_closedBall.trans (hsub z hz)),
        (hf i).continuousOn.mono (closure_ball_subset_closedBall.trans (hsub z hz))⟩
    · exact fun y hy => hu y (hsub z hz (sphere_subset_closedBall hy)) i
  have hxi := hb.mono' (hm x) (Eventually.of_forall (hu x hx))
  obtain ⟨_,hh⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (ball_mem_nhds x hr) (Eventually.of_forall hm) hxi hmeas
    (Eventually.of_forall hder) (hb.div_const r)
    (Eventually.of_forall fun i z hz => hd i z (hsub z hz (mem_closedBall_self hr.le)))
  exact hh.differentiableAt.differentiableWithinAt

end Melting.Upper
