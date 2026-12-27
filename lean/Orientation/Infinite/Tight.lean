import Orientation.Infinite.Truncate

/-! Use the closed square as a compact envelope and budget an individual tail
probability for each discrete slip. The upper endpoint is excluded later by DLR. -/
noncomputable section
open MeasureTheory Filter Topology Real Metric
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Orientation.Infinite
variable {w : Core} {w₀ β C c ε : ℝ} {K : Prefactor}

def cells : Set State := {s | ∀ x, s.1 x ∈ unitCell}

lemma avg_cells (hw : admissibleCore w₀ w) (hb : 0 < β) (n : ℕ) :
    ∀ᵐ s ∂avg w β n, s ∈ cells := by
  have hm : MeasurableSet cells := by
    simp only [cells,Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => ((measurable_pi_apply x).comp measurable_fst)
      (measurableSet_Ico.prod measurableSet_Ico)
  let g := cellsᶜ.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hm.compl
  have hR : ∀ s, |g s| ≤ 1 := by intro s; simp [g,Set.indicator]; split <;> simp
  have hz (Λ : Region) : gibbs Λ w β g = 0 := by
    have he : ∀ᵐ p ∂reference Λ, density Λ w β 0 0 0 p * g (fill Λ 0 p) = 0 := by
      filter_upwards [ae_cell Λ] with p hp
      have h : fill Λ 0 p ∈ cells := by
        intro x
        by_cases hx : x ∈ Λ
        · simp only [fill,hx,↓reduceDIte]
          exact hp ⟨_,hx⟩
        simp [fill,hx,unitCell]
      simp [g,h]
    rw [gibbs,resample,integral_eq_zero_of_ae he,zero_div]
  have := avg_prob hw hb n
  have h : (∫ s, g s ∂avg w β n) = 0 := by
    rw [avg_integral hw hb n hg hR]; simp only [hz,mean_const]
  have hn : 0 ≤ g := fun s => by simp [g,Set.indicator]; split <;> simp
  have hi : Integrable g (avg w β n) := .of_bound hg.aestronglyMeasurable 1 (.of_forall hR)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp h] with s hs
  simpa [g,Set.indicator] using hs

lemma norm_u {s : State} (hs : s ∈ cells) (x : T) : ‖u s x‖ ≤ 2 := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hs x
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [u,cart,max_le_iff,abs_le]
  have ht : √3 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  constructor <;> constructor <;> nlinarith [Real.sqrt_nonneg 3]

lemma slip_le {s : State} (hs : s ∈ cells) (e : Edge) {L : ℝ} (h : sq (B s e) < L) :
    ‖s.2 e‖ ≤ 2*(4+√L) := by
  have hn : ‖B s e‖ ≤ √L :=
    Real.le_sqrt_of_sq_le ((norm_sq_le _).trans h.le)
  have hl : ‖lat (s.2 e)‖ ≤ 4+√L := by
    rw [show lat (s.2 e) = (u s (head e) - u s (tail e)) - B s e by simp [B,d]]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (by linarith [norm_u hs (head e),norm_u hs (tail e)])) hn)
  set v := lat (s.2 e) with hv
  have h₁ := lattice_norm_le (s.2 e)
  rw [← hv,sq,dot] at h₁
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hl
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hl.1 2
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hl.2 2
  rw [sq_abs] at h₂ h₃
  nlinarith [sqrt_nonneg L,norm_nonneg (s.2 e)]

lemma tight_avg (hw : admissibleCore w₀ w) (hb : 0 < β) (hc : 0 < C)
    (H : FiniteBounds w β C c ε K) : IsTightMeasureSet (Set.range (avg w β)) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro η hη
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable hη.ne' Edge
  let L := fun e => 2*(C/β)/(δ e : ℝ)
  let X := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
  let Y := fun e => closedBall (0:T) (2*(4+√(L e)))
  let A : Set State := (Set.univ.pi fun _ => X) ×ˢ (Set.univ.pi Y)
  refine ⟨A,(isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)).prod
    (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)),?_⟩
  rintro _ ⟨n,rfl⟩
  have := avg_prob hw hb n
  let E := fun e => {s | L e ≤ sq (B s e)}
  have hsub : Aᶜ ≤ᵐ[avg w β n] ⋃ e, E e := by
    filter_upwards [avg_cells hw hb n] with s hcell
    intro h
    by_contra h'
    apply h
    refine ⟨fun x _ => ?_,fun e _ => ?_⟩
    · exact ⟨Set.Ico_subset_Icc_self (hcell x).1,Set.Ico_subset_Icc_self (hcell x).2⟩
    have hl : sq (B s e) < L e := lt_of_not_ge fun he => h' (Set.mem_iUnion.mpr ⟨e,he⟩)
    simpa [Y,mem_closedBall] using slip_le hcell e hl
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum ?_).trans hs.le))
  intro e
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top,ENNReal.coe_toReal]
  obtain ⟨hi,hl⟩ := avg_B hw hb H e n
  have h := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun s => sq_nonneg' (B s e))
    hi (L e)).trans hl
  have hd : 0 < (δ e:ℝ) := by exact_mod_cast hδ e
  change (avg w β n).real (E e) ≤ (δ e:ℝ)
  apply le_of_mul_le_mul_left _ (show 0 < L e by unfold L; positivity)
  exact h.trans (div_mul_cancel₀ _ hd.ne').ge

theorem weak_exists (hw : admissibleCore w₀ w) (hb : 0 < β) (hc : 0 < C)
    (H : FiniteBounds w β C c ε K) :
    ∃ μ : Measure State, IsProbabilityMeasure μ ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ WeakLimit (avg w β) μ l := by
  let ν : ℕ → ProbabilityMeasure State := fun n => ⟨avg w β n,avg_prob hw hb n⟩
  have ht : IsTightMeasureSet {(ν n : Measure State) | n} := tight_avg hw hb hc H
  have hcpt : IsCompact (closure (Set.range ν)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using ht)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨μ,_,hμ : Tendsto ν U (𝓝 _)⟩ := hcpt.ultrafilter_le_nhds (U.map ν)
    (.trans (by simp) (monotone_principal subset_closure))
  refine ⟨μ,μ.property,U,inferInstance,Ultrafilter.of_le _,?_⟩
  intro g hg R hR
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg R hR)

end Orientation.Infinite
