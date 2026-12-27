import Melting.Upper.Concentration

/-! Pin any family of real and integer coordinates at once. The target
need only map to realizable points of the original field group. We do
not need an inverse change of variables on the omitted coordinates. -/
noncomputable section
open Orientation.Joint MeasureTheory Real Finset
namespace Melting.Upper.Restrict

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [NeZero μ] {Γ : AddSubgroup G} {f : G → ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

lemma Test.at_origin (h : CellLaw μ Γ) {T : G →+ X} (ht : Readable Γ T)
    {Φ : X → ℝ} (hc : Continuous Φ) (he : ∀ x, f x = Φ (T x))
    (hi : Integrable f μ) (hp : Positive μ Γ f) : 0 ≤ f 0 := by
  let e := (Module.finBasis ℝ X).equivFun.toContinuousLinearEquiv
  let L := fun i => ((LinearMap.proj i).comp e.toLinearMap).toAddMonoidHom.comp T
  have hr : Rows Γ L := by
    refine ⟨fun i => ht.2 ((LinearMap.proj i).comp e.toLinearMap),?_⟩
    intro i m hm
    change e (T m) i = _
    rw [ht.1 _ hm,map_zero]; rfl
  apply eval_zero h hr hi hp
  intro hn
  rw [he,map_zero] at hn
  have hh : Continuous (Φ ∘ e.symm) := hc.comp e.symm.continuous
  have hu : (Φ ∘ e.symm) 0 < 0 := by simpa
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hh (continuous_const (y := (0:ℝ)))).mem_nhds hu)
  refine ⟨(δ/2)^2,by positivity,?_⟩
  intro x hx
  have hs : ‖e (T x)‖ ≤ δ/2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Real.norm_eq_abs,sq_abs]
    exact (single_le_sum (f := fun i => L i x ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans hx
  have hf := hd (show e (T x) ∈ Metric.ball 0 δ from Metric.mem_ball.mpr
    (by rw [dist_zero_right]; linarith))
  change Φ (e.symm (e (T x))) < 0 at hf
  rw [e.symm_apply_apply] at hf
  rwa [he]

theorem Test.compare (H : Test μ Γ f) (h : CellLaw μ Γ) {T : G →+ X} (ht : Readable Γ T)
    {Φ : X → ℝ} (hc : Continuous Φ) (he : ∀ x, f x = Φ (T x))
    {I : Type} [Fintype I] (x : I → G) :
    Compare (fun i j => f (x i - x j)) 0 0 := by
  intro a
  have hp : 0 ≤ waveSum (fun i j => f (x i - x j)) a := by
    let Ψ := fun y => ∑ i, ∑ j, Φ (T (x i - x j) + y) * cos (a i - a j)
    have hΨ : Continuous Ψ := by unfold Ψ; fun_prop
    have hh := Test.at_origin h ht hΨ (f := shifted f x a)
      (fun z => by simp only [shifted,Ψ,he,map_add,map_sub])
      (H.shifted_int h x a) (H.shifted_pos h x a)
    simpa only [shifted,add_zero,waveSum] using hh
  refine ⟨hp,fun r => ?_⟩
  rw [add_zero,sub_zero,neg_zero,exp_zero,mul_one,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp r,add_one_le_exp (-r)]) hp

variable {J : Type} [AddCommGroup J] [MeasurableSpace J] [MeasurableAdd₂ J] [MeasurableNeg J]
  {ν : Measure J} [SFinite ν] [NeZero ν] {Δ : AddSubgroup J}
  {Y : Type} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

/-- Positive definite restriction, including a positive semidefinite
increment of the energy. Multiplicities in the target are allowed. -/
theorem Test.subgroup (H : Test μ Γ f) (h : CellLaw μ Γ) {T : G →+ X} (ht : Readable Γ T)
    {Φ : X → ℝ} (hc : Continuous Φ) (he : ∀ x, f x = Φ (T x))
    (A : J →+ X) (ha : ∀ z, ∃ x, T x = A z)
    (B : J →+ Y) (hb : Readable Δ B)
    (Q : QuadraticForm ℝ Y) (hn : ∀ y, 0 ≤ Q y)
    (W : Window.Data ν Δ)
    {g : J → ℝ} (hg : ∀ z, g z = Φ (A z) * exp (-Q (B z)))
    (hm : Measurable g) (hi : Integrable g ν)
    (hΔ : ∀ u ∈ Δ, ∀ z, g (u+z) = g z) (hv : ∀ z, g (-z) = g z) :
    0 ≤ ∫ z, g z ∂ν := by
  obtain ⟨L,_,hL⟩ := as_squares B hb Q hn
  apply Window.positive_integral W hm hi hΔ hv
  intro n z
  choose x hx using fun i => ha (z i)
  have hp := (H.compare h ht hc he x).bonds (by norm_num : (0:ℝ)<2)
    univ (fun i j => L i (z j)) 0
  have eq (i j : Fin n) : g (z i - z j) =
      f (x i-x j) * exp (-2 * (∑ r, (L r (z i)-L r (z j))^2)/2) := by
    rw [hg,he,hL,squares,map_sub,map_sub,hx,hx]
    simp_rw [map_sub]
    ring_nf
  simp_rw [eq]
  simpa [waveSum] using (hp 0).1

end Melting.Upper.Restrict
