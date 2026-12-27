import Orientation.Infinite.Kernel

/-! Continuity in the exterior state. Each convergent sequence and its limit
form a compact set, so one Gaussian envelope suffices along the sequence.
At zero mass the same forbidden slip arrays persist throughout a neighborhood. -/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ENNReal
namespace Orientation.Infinite

variable {w₀ β R : ℝ} {w : Core} {g : State → ℝ} (Λ : Region)

lemma compact_upper (hw : admissibleCore w₀ w) (hb : 0 < β)
    {S : Set State} (hS : IsCompact S) :
    ∃ c K : ℝ, 0 < c ∧ ∀ s ∈ S, ∀ p : Sample Λ, p.2 ∈ cell Λ →
      density Λ w β 0 0 s p ≤ exp (K-c*‖p.1‖^2) := by
  obtain ⟨c,hc,hmin⟩ := coercive Λ
  have hq (f : Face) : Continuous fun s => sq (lat (q s f)) :=
    (continuous_of_discreteTopology (f := fun x => sq (lat x))).comp (cont_q f)
  have ht : Continuous (penalty Λ 0 0) :=
    (continuous_const.mul (cont_elastic Λ)).add (continuous_finsetSum _ fun f _ => hq f)
  have hp : Continuous fun z : State × Disp Λ => penalty Λ 0 0 (fill Λ z.1 (0,z.2)) :=
    ht.comp ((cont_fill Λ).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  obtain ⟨K,hK⟩ := (hS.prod (isCompact_closedBall (0 : Disp Λ) 1)).exists_bound_of_continuousOn
    hp.continuousOn
  let l := min (1/2) w₀
  have hl : 0 < l := lt_min (by norm_num) hw.1
  refine ⟨β*l*(c/2),β*l*K,by positivity,fun s hs p hcell => ?_⟩
  have h := hmin (asReal p.1)
  rw [asReal_norm,embed_slip Λ s p] at h
  have h' := h.trans (penalty_pair Λ 0 0 _ _)
  have hh := hK (s,p.2) ⟨hs,by simpa using norm_cell hcell⟩
  have ht' : c/2*‖p.1‖^2-K ≤ penalty Λ 0 0 (fill Λ s p) := by
    have hle : penalty Λ 0 0 (fill Λ s (0,p.2)) ≤ K := (le_abs_self _).trans hh
    linarith
  unfold density weight
  split
  · exact exp_nonneg _
  next hf =>
    rw [exp_le_exp]
    have h₁ := (mul_le_mul_of_nonneg_left ht' hl.le).trans (penalty_le Λ 0 0 _ hw hf)
    linarith only [mul_le_mul_of_nonneg_left h₁ hb.le]

set_option maxHeartbeats 600000 in
lemma cont_num (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hg : Continuous g) (hR : ∀ s, |g s| ≤ R) :
    Continuous fun s => ∫ p, density Λ w β 0 0 s p * g (fill Λ s p) ∂reference Λ := by
  apply continuous_iff_seqContinuous.mpr
  intro a s ha
  obtain ⟨c,K,hc,H⟩ := compact_upper Λ hw hb ha.isCompact_insert_range
  have hi : Integrable (fun p : Sample Λ => exp (K-c*‖p.1‖^2)) (reference Λ) := by
    simpa [reference] using
      (slipTail ↥(edges Λ) c K 0 hc 0).comp_fst (volume.restrict (cell Λ))
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (int_num Λ hw hb hg.measurable hR (a n)).aestronglyMeasurable)
    (hi.mul_const R) ?_ ?_
  · intro n
    filter_upwards [ae_cell Λ] with p hp
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (density_nonneg Λ 0 0 (a n) w β p)]
    exact mul_le_mul (H _ (Or.inr ⟨n,rfl⟩) p hp) (hR _) (abs_nonneg _) (exp_nonneg _)
  · filter_upwards with p
    have ht : Tendsto (fun n => (a n,p)) atTop (𝓝 (s,p)) := ha.prodMk_nhds tendsto_const_nhds
    exact ((cont_dens Λ w β).continuousAt.tendsto.comp ht).mul (hg.continuousAt.tendsto.comp ((cont_fill Λ).continuousAt.tendsto.comp ht))

lemma near_cores (s : State) :
    ∀ᶠ y in 𝓝 s, ∀ p, cores Λ w (fill Λ y p) = cores Λ w (fill Λ s p) := by
  have h (e : Edge) : ∀ᶠ y in 𝓝 s, ∀ p, (fill Λ y p).2 e = (fill Λ s p).2 e := by
    have he : Continuous (fun y : State => y.2 e) := (continuous_apply e).comp continuous_snd
    have h₀ : ∀ᶠ z in 𝓝 (s.2 e), z = s.2 e := by rw [nhds_discrete]; simp
    filter_upwards [(he.tendsto s).eventually h₀] with y hy
    intro p
    simp only [fill]
    split <;> first | rfl | exact hy
  have hh (f : Face) : ∀ᶠ y in 𝓝 s, ∀ p, q (fill Λ y p) f = q (fill Λ s p) f := by
    obtain ⟨x,b'⟩ := f
    filter_upwards [h (x,0),h (x,1),h (x,2),h (x+a,1),h (x+b,0)] with y h₁ h₂ h₃ h₄ h₅
    simp [q,curl,h₁,h₂,h₃,h₄,h₅]
  filter_upwards [(eventually_all_finset (faces Λ)).mpr (fun f _ => hh f)] with y hy
  intro p
  exact Finset.sum_congr rfl fun f hf => congrArg w (hy f hf p)

theorem cont_kernel (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hg : Continuous g) (hR : ∀ s, |g s| ≤ R) :
    Continuous fun s => resample Λ w β s g := by
  have hm : Continuous (mass Λ w β 0 0) := by
    unfold mass; simpa [mass] using cont_num Λ hw hb (g := fun _ => 1) continuous_const (R := 1) (by simp)
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : mass Λ w β 0 0 s = 0
  · have hz := (integral_eq_zero_iff_of_nonneg (density_nonneg Λ 0 0 s w β)
      (integrable_density Λ 0 0 s hw hb)).mp hs
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [near_cores (w := w) Λ s] with y hy
    have h : mass Λ w β 0 0 y = 0 := by
      apply (integral_eq_zero_iff_of_nonneg (density_nonneg Λ 0 0 y w β)
        (integrable_density Λ 0 0 y hw hb)).mpr
      filter_upwards [hz] with p hp
      simp [density,weight,hy] at hp ⊢
      exact hp
    simp [resample,h]
  · exact (cont_num Λ hw hb hg hR).continuousAt.div hm.continuousAt hs

end Orientation.Infinite
