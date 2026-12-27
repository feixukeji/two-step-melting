import Melting.Upper.Cauchy
import Melting.Upper.Contour
import Mathlib.Analysis.Complex.TaylorSeries

/-! Measurability of an analytic translate follows from its real trace.
No regularity is required of the choices used to construct the branch. -/
noncomputable section
open Orientation Real MeasureTheory Metric Filter
open scoped Topology
namespace Melting.Upper

variable {E : Type} [MeasurableSpace E] {μ : Measure E}

private theorem deriv_meas {F : ℂ → E → ℂ}
    (hd : ∀ y, DifferentiableOn ℂ (fun z => F z y) disk)
    (hm : ∀ r : ℝ, (r:ℂ) ∈ disk → AEStronglyMeasurable (F r) μ) (r : ℝ)
    (hr : (r:ℂ) ∈ disk) :
    AEStronglyMeasurable (fun y => deriv (fun z => F z y) (r:ℂ)) μ := by
  classical
  let g := fun (t : ℝ) (y : E) =>
    if (↑(r+t):ℂ) ∈ disk then (t:ℂ)⁻¹ * (F (r+t:ℝ) y - F r y) else 0
  have hi (t : ℝ) : AEStronglyMeasurable (g t) μ := by
    unfold g
    split
    next h => exact aestronglyMeasurable_const.mul ((hm _ h).sub (hm _ hr))
    exact aestronglyMeasurable_const
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) hi (Eventually.of_forall fun y => ?_)
  have hh := ((hd y).differentiableAt (show disk ∈ 𝓝 (r:ℂ) from isOpen_ball.mem_nhds hr)).hasDerivAt.comp_ofReal.tendsto_slope_zero
  have hcont : Continuous (fun t : ℝ => (↑(r+t):ℂ)) := by fun_prop
  have hh' : ∀ᶠ t in 𝓝[≠] (0:ℝ), (↑(r+t):ℂ) ∈ disk := by
    apply mem_nhdsWithin_of_mem_nhds
    exact hcont.continuousAt (isOpen_ball.mem_nhds (by simpa using hr : (↑(r+(0:ℝ)):ℂ) ∈ disk))
  apply hh.congr'
  filter_upwards [hh'] with t ht
  simp only [g,ite_eq_left ht,Complex.real_smul,Complex.ofReal_inv]

theorem trace_meas {F : ℂ → E → ℂ}
    (hd : ∀ y, DifferentiableOn ℂ (fun z => F z y) disk)
    (hm : ∀ r : ℝ, (r:ℂ) ∈ disk → AEStronglyMeasurable (F r) μ)
    (z : ℂ) (hz : z ∈ disk) : AEStronglyMeasurable (F z) μ := by
  let g := fun (n : ℕ) (z : ℂ) y => iteratedDeriv n (fun z => F z y) z
  have hh (n) : (∀ y, DifferentiableOn ℂ (fun z => g n z y) disk) ∧
      ∀ r : ℝ, (r:ℂ) ∈ disk → AEStronglyMeasurable (g n r) μ := by
    induction n with
    | zero => simpa only [g,iteratedDeriv_zero] using And.intro hd hm
    | succ n ih =>
      simp only [g,iteratedDeriv_succ] at *
      exact ⟨fun y => (ih.1 y).deriv isOpen_ball,deriv_meas (F := g n) ih.1 ih.2⟩
  have he : F z = fun y => ∑' n : ℕ,
      (n.factorial:ℂ)⁻¹*g n 0 y*(z-0)^n :=
    funext fun y => (Complex.taylorSeries_eq_on_ball' hz (hd y)).symm
  rw [he]
  apply AEStronglyMeasurable.tsum
  intro n
  have hn := (hh n).2 0 (by simpa using zero_disk)
  rw [Complex.ofReal_zero] at hn
  exact (aestronglyMeasurable_const.mul hn).mul aestronglyMeasurable_const

omit [MeasurableSpace E] in
/-- A family of uniformly bounded analytic extensions along all small
real directions forces continuity of the trace. -/
lemma trace_continuous [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℂ)
    {R M : ℝ} (hR : 0 < R)
    (h : ∀ X U : E, ‖U‖ ≤ R → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F disk ∧
      (∀ z ∈ disk, ‖F z‖ ≤ M) ∧ ∀ a : ℝ, (a:ℂ) ∈ disk → F a = f (a • U + X)) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_locally_lipschitz (show 0 < R/2 by positivity) (4*M/R)
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  by_cases he : y = x
  · simp [he]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let v := (R/‖y-x‖) • (y-x)
  have hv : ‖v‖ ≤ R := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < R/‖y-x‖),div_mul_cancel₀ _ hn.ne']
  obtain ⟨F,hd,hb,ht⟩ := h x v hv
  let a := ‖y-x‖/R
  have ha : ‖(a:ℂ)‖ = a := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold a; positivity)]
  have h1 : ‖(a:ℂ)‖ ≤ 1/2 := by rw [ha]; unfold a; rw [div_le_div_iff₀ hR (by norm_num)]; linarith
  have h0 : F 0 = f x := by simpa using ht 0 (by simpa using zero_disk)
  have h2 : (a:ℂ) ∈ disk := mem_ball.mpr (by rw [dist_zero_right]; linarith)
  have hi : ball (0:ℂ) 1 ⊆ disk := ball_subset_ball (by norm_num : (1:ℝ) ≤ 2)
  have hn' := Cauchy.linear (hd.mono hi) (fun z hz => hb z (hi hz)) h1
  have he' : a • v+x = y := by
    unfold a v
    rw [smul_smul,show ‖y-x‖/R * (R/‖y-x‖) = 1 by field_simp,one_smul,sub_add_cancel]
  rw [ht a h2,he',h0,ha] at hn'
  exact hn'.trans_eq (by rw [dist_eq_norm]; unfold a; ring)

end Melting.Upper
