import Melting.Infinite.Fields

noncomputable section
open Orientation MeasureTheory Filter Topology Real Metric
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Melting.Infinite

variable {w E β : ℝ}

lemma meas_rep : MeasurableSet {z | representative z} := by
  change MeasurableSet ({z : Config | ∀ x, z.1.1 x ∈ unitCell} ∩
    {z : Config | ∀ x, Ω z x / √3 ∈ Set.Ico (0:ℝ) 1})
  simp only [Set.ofPred_forall]
  exact (MeasurableSet.iInter fun x => ((measurable_pi_apply x).comp measurable_fst.fst)
    (measurableSet_Ico.prod measurableSet_Ico)).inter
      (MeasurableSet.iInter fun x => ((cont_Ω x).measurable.div_const _) measurableSet_Ico)

lemma avg_rep (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (n : ℕ) :
    ∀ᵐ z ∂avg w E β n, representative z := by
  let S := {z | representative z}
  let f := Sᶜ.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator meas_rep.compl
  have hR : ∀ s, |f s| ≤ 1 := by intro s; simp [f,Set.indicator]; split <;> simp
  have hz (Λ : Region) : expect Λ w E β (f ∘ canonical) = 0 := by
    have he : ∀ᵐ t ∂ref Λ, ρ Λ w E β 0 t * (f ∘ canonical) (draw Λ 0 t) = 0 := by
      filter_upwards [ref_cell Λ] with t ht
      have h : canonical (draw Λ 0 t) ∈ S := by
        refine ⟨fun x => ?_,canonical_angle _⟩
        change (fill Λ 0 (t.1.1,t.2)).1 x ∈ unitCell
        by_cases hx : x ∈ Λ
        · simpa only [fill,hx,↓reduceDIte] using ht ⟨x,hx⟩
        · simp [fill,hx,unitCell]
      simp [f,h]
    rw [expect,integral_eq_zero_of_ae he,zero_div]
  have := avg_prob hw hE hb n
  have h : (∫ s, f s ∂avg w E β n) = 0 := by
    rw [avg_integral hw hE hb n hf hR]; simp only [hz,Orientation.Infinite.mean_const]
  have hn : 0 ≤ f := fun s => by simp [f,Set.indicator]; split <;> simp
  have hi : Integrable f (avg w E β n) := .of_bound hf.aestronglyMeasurable 1 (.of_forall hR)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp h] with s hs
  simpa [f,Set.indicator,S] using hs

lemma angle_small {z : Config} (hz : representative z) (x) : Ω z x ^ 2 ≤ 3 := by
  obtain ⟨hl,hu⟩ := hz.2 x
  have ht : (0:ℝ) < √3 := by positivity
  have hn : 0 ≤ Ω z x := by simpa using (le_div_iff₀ ht).mp hl
  have hh := (div_lt_iff₀ ht).mp hu
  rw [one_mul] at hh
  exact (pow_le_pow_left₀ hn hh.le 2).trans_eq (sq_sqrt (by norm_num))

lemma decomposition (e : Edge) (v : V) :
    Orientation.sq v = dot (dir e) v ^ 2 + dot (J (dir e)) v ^ 2 := by
  have h := dir_unit e
  rw [← one_mul (Orientation.sq v),← h]
  simp [Orientation.sq,dot,J]; ring

lemma small_discrete {z : Config} (hz : representative z) (e) {L : ℝ} (h : localSize e z < L) :
    ‖z.1.2 e‖ ≤ 2*(4+√(2*L+6)) ∧ ‖z.2 e‖ ≤ √(L+6) := by
  unfold localSize at h
  have ht := angle_small hz (tail e)
  have hh := angle_small hz (head e)
  constructor
  · apply Orientation.Infinite.slip_le hz.1
    rw [decomposition]
    change stretch e z ^ 2 + _ < _
    have hd : dot (J (dir e)) (B z.1 e) = fluct e z + Ω z (tail e) := by simp [fluct]
    rw [hd]
    linarith only [ht,h,sq_nonneg (stretch e z),sq_nonneg (grad e z),
      sq_nonneg (fluct e z - Ω z (tail e))]
  · apply Real.le_sqrt_of_sq_le
    rw [Int.norm_eq_abs,sq_abs]
    have eq : √3 * (z.2 e : ℝ) = Ω z (head e) - Ω z (tail e) - grad e z := by
      unfold grad g Ω; ring
    have hs := congrArg (fun t : ℝ => t^2) eq
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hs
    linarith only [ht,hh,h,hs,sq_nonneg (stretch e z),sq_nonneg (fluct e z),
      sq_nonneg (Ω z (head e) + Ω z (tail e)),sq_nonneg (Ω z (head e) + grad e z),
      sq_nonneg (Ω z (tail e) - grad e z)]

theorem tight_avg (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    IsTightMeasureSet (Set.range (avg w E β)) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro η hη
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable hη.ne' Edge
  let L := fun e => 2*budget w E β/(δ e : ℝ)
  let U := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
  let V₁ := fun e => closedBall (0:T) (2*(4+√(2*L e+6)))
  let V₂ := fun e => closedBall (0:ℤ) (√(L e+6))
  let A : Set Config := ((Set.univ.pi fun _ => U) ×ˢ (Set.univ.pi V₁)) ×ˢ (Set.univ.pi V₂)
  refine ⟨A,((isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)).prod
    (isCompact_univ_pi (fun _ => isCompact_closedBall _ _))).prod
    (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)),?_⟩
  rintro _ ⟨n,rfl⟩
  have := avg_prob hw hE hb n
  let bad := fun e => {z | L e ≤ localSize e z}
  have hsub : Aᶜ ≤ᵐ[avg w E β n] ⋃ e, bad e := by
    filter_upwards [avg_rep hw hE hb n] with z hz
    intro h
    by_contra h'
    apply h
    have hl (e) : localSize e z < L e := lt_of_not_ge fun he => h' (Set.mem_iUnion.mpr ⟨e,he⟩)
    refine ⟨⟨fun x _ => ?_,fun e _ => ?_⟩,fun e _ => ?_⟩
    · exact ⟨Set.Ico_subset_Icc_self (hz.1 x).1,Set.Ico_subset_Icc_self (hz.1 x).2⟩
    · simpa [V₁,mem_closedBall] using (small_discrete hz e (hl e)).1
    · simpa [V₂,mem_closedBall] using (small_discrete hz e (hl e)).2
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum ?_).trans hs.le))
  intro e
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top,ENNReal.coe_toReal]
  obtain ⟨hi,hl⟩ := local_moment hw hE hb e n
  have h := (mul_meas_ge_le_integral_of_nonneg (.of_forall (local_nn e)) hi (L e)).trans hl
  have hd : 0 < (δ e:ℝ) := by exact_mod_cast hδ e
  have hc := budget_pos hw hE hb
  change (avg w E β n).real (bad e) ≤ (δ e:ℝ)
  apply le_of_mul_le_mul_left _ (show 0 < L e by unfold L; positivity)
  exact h.trans (div_mul_cancel₀ _ hd.ne').ge

theorem weak_exists (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    ∃ μ : Measure Config, IsProbabilityMeasure μ ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ WeakLimit (avg w E β) μ l := by
  let ν : ℕ → ProbabilityMeasure Config := fun n => ⟨avg w E β n,avg_prob hw hE hb n⟩
  have ht : IsTightMeasureSet {(ν n : Measure Config) | n} := tight_avg hw hE hb
  have hcpt : IsCompact (closure (Set.range ν)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using ht)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨μ,_,hμ : Tendsto ν U (𝓝 _)⟩ := hcpt.ultrafilter_le_nhds (U.map ν)
    (.trans (by simp) (monotone_principal subset_closure))
  refine ⟨μ,μ.property,U,inferInstance,Ultrafilter.of_le _,?_⟩
  intro g hg R hR
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg R hR)


end Melting.Infinite
