import Orientation.Strain
import Orientation.Inversion
import Mathlib.Probability.Moments.MGFAnalytic

/-! Analyticity under strain and the zero-strain Hessian. Inversion
identifies the centered variance with the raw second moment. -/
noncomputable section
open MeasureTheory Real ProbabilityTheory
namespace Orientation

def bare (Λ : Region) (F : Strain) := ∑ e ∈ edges Λ, strain F e ^ 2

def ensemble (Λ : Region) (w : Core) (β : ℝ) :=
  (reference Λ).withDensity (fun p => ENNReal.ofReal (density Λ w β 0 0 0 p))

def tilt (Λ : Region) (β : ℝ) (F : Strain) (p : Sample Λ) :=
  -β * strainWork Λ F (fill Λ 0 p)

lemma integral_ensemble (Λ : Region) (w : Core) (β : ℝ) (g : Sample Λ → ℝ) :
    (∫ p, g p ∂ensemble Λ w β) = ∫ p, density Λ w β 0 0 0 p * g p ∂reference Λ := by
  rw [ensemble,integral_withDensity_eq_integral_toReal_smul
    (measurable_density Λ 0 0 0 w β).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg Λ 0 0 0 w β _),smul_eq_mul]

lemma elastic_expand (Λ : Region) (F : Strain) (t : ℝ) (s : State) :
    elastic Λ F t s = elastic Λ 0 0 s + t * strainWork Λ F s + t^2 * bare Λ F / 2 := by
  unfold elastic strainWork bare
  simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

lemma density_tilt (Λ : Region) (w : Core) (β : ℝ) (F : Strain) (t : ℝ) (p : Sample Λ) :
    density Λ w β 0 0 0 p * exp (t * tilt Λ β F p) =
      exp (β * bare Λ F / 2 * t^2) * density Λ w β F t 0 p := by
  unfold density weight
  split
  · simp
  · rw [← exp_add,← exp_add,elastic_expand Λ F t]
    unfold tilt
    congr 1
    ring

variable (Λ : Region) {w : Core} {w₀ β : ℝ} (F : Strain)

lemma tilt_domain (hw : admissibleCore w₀ w) (hb : 0 < β) :
    interior (integrableExpSet (tilt Λ β F) (ensemble Λ w β)) = Set.univ := by
  suffices integrableExpSet (tilt Λ β F) (ensemble Λ w β) = Set.univ by simp [this]
  apply Set.eq_univ_of_forall
  intro t
  change Integrable (fun p => exp (t * tilt Λ β F p)) (ensemble Λ w β)
  rw [ensemble,integrable_withDensity_iff (measurable_density Λ 0 0 0 w β).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg Λ 0 0 0 w β _)]
  simp_rw [mul_comm (exp _) (density _ _ _ _ _ _ _),density_tilt]
  exact (integrable_density Λ F t 0 hw hb).const_mul _

lemma mgf_mass (w : Core) (β t : ℝ) :
    mgf (tilt Λ β F) (ensemble Λ w β) t =
      exp (β * bare Λ F / 2 * t^2) * mass Λ w β F t 0 := by
  rw [mgf, integral_ensemble]
  simp_rw [density_tilt]
  rw [integral_const_mul,mass]

lemma free_cgf (hw : admissibleCore w₀ w) (hb : 0 < β) :
    freeEnergy Λ w β F = fun t =>
    (-log ((√3/2)^Λ.card) + β * bare Λ F / 2 * t^2 -
      cgf (tilt Λ β F) (ensemble Λ w β) t) / (β * Λ.card) := by
  funext t
  have hm := mass_pos Λ F t 0 hw hb (vacuum_allowed hw)
  rw [freeEnergy,Z,log_mul (by positivity) hm.ne',cgf,mgf_mass,log_mul (exp_pos _).ne' hm.ne',
    log_exp]
  ring

private lemma second_formula (A B D : ℝ) (g : ℝ → ℝ) (hg : AnalyticOnNhd ℝ g Set.univ) :
    let f := fun t => (A+B*t^2-g t)/D
    ContDiff ℝ 2 f ∧ deriv (deriv f) 0 = (2*B - iteratedDeriv 2 g 0) / D := by
  have hc : ContDiff ℝ 2 g := hg.contDiff
  constructor
  · fun_prop
  · have hder : deriv (fun t => (A+B*t^2-g t)/D) =
        fun t => (2*B*t - deriv g t)/D := by
      funext t
      have h := (((((hasDerivAt_id' t).pow 2).const_mul B).const_add A).sub
        (hg t (Set.mem_univ _)).differentiableAt.hasDerivAt).div_const D
      erw [h.deriv]
      norm_num
      ring
    rw [hder,iteratedDeriv_succ,iteratedDeriv_one]
    have h := (((hasDerivAt_id' (0:ℝ)).const_mul (2*B)).sub
      (hg 0 (Set.mem_univ _)).deriv.differentiableAt.hasDerivAt).div_const D
    simpa using h.deriv

lemma tilt_centered (hw : admissibleCore w₀ w) (β : ℝ) :
    (∫ p, tilt Λ β F p ∂ensemble Λ w β) = 0 := by
  rw [integral_ensemble]
  apply odd_mean hw
  · intro m p
    simp [tilt,strainWork,P,gauge_B]
  · intro p
    simp [tilt,strainWork,P_inv,Finset.sum_neg_distrib]

theorem hessian (hw : admissibleCore w₀ w) (hb : 0 < β) (hn : Λ.Nonempty) :
    let f := freeEnergy Λ w β F
    let gap := bare Λ F / Λ.card - deriv (deriv f) 0
    ContDiff ℝ 2 f ∧ 0 ≤ gap ∧ gap =
      β / Λ.card * gibbs Λ w β (fun s => strainWork Λ F s ^ 2) := by
  have hA : AnalyticOnNhd ℝ (cgf (tilt Λ β F) (ensemble Λ w β)) Set.univ := by
    rw [← tilt_domain Λ F hw hb]
    exact analyticOnNhd_cgf
  have ht : 0 ∈ interior (integrableExpSet (tilt Λ β F) (ensemble Λ w β)) := by
    rw [tilt_domain Λ F hw hb]; trivial
  have hN : (0:ℝ) < Λ.card := by exact_mod_cast Finset.card_pos.mpr hn
  let v := iteratedDeriv 2 (cgf (tilt Λ β F) (ensemble Λ w β)) 0
  have h₀ : 0 ≤ v := by
    rw [show v = _ from iteratedDeriv_two_cgf_eq_integral ht]
    exact div_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (exp_nonneg _)) mgf_nonneg
  have h₁ : v = β^2 * gibbs Λ w β (fun s => strainWork Λ F s ^ 2) := by
    unfold v
    rw [iteratedDeriv_two_cgf ht]
    rw [deriv_cgf_zero ht,tilt_centered Λ F hw,zero_div,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero]
    rw [mgf_mass, integral_ensemble]
    have he (p : Sample Λ) :
        density Λ w β 0 0 0 p * (tilt Λ β F p ^ 2 * exp (0 * tilt Λ β F p)) =
        β^2 * (density Λ w β 0 0 0 p * strainWork Λ F (fill Λ 0 p)^2) := by
      simp [tilt]; ring
    simp_rw [he]
    rw [integral_const_mul]
    simp [gibbs,resample,mass,elastic,density,weight,mul_div_assoc]
  have h := second_formula (-log ((√3/2)^Λ.card)) (β*bare Λ F/2)
    (β*Λ.card) _ hA
  rw [free_cgf Λ F hw hb]
  refine ⟨h.1,?_⟩
  rw [h.2]
  have he : bare Λ F / Λ.card - (2 * (β * bare Λ F / 2) - v) / (β * Λ.card) =
      v / (β * Λ.card) := by field_simp; ring
  rw [he]
  refine ⟨div_nonneg h₀ (by positivity),?_⟩
  rw [h₁]
  field_simp

theorem hessian_bounds (hw : admissibleCore w₀ w) (hb : 0 < β) (hn : Λ.Nonempty) :
    let f := freeEnergy Λ w β F
    let gap := bare Λ F / Λ.card - deriv (deriv f) 0
    ContDiff ℝ 2 f ∧ 0 ≤ gap ∧ gap ≤
      β / Λ.card * gibbs Λ w β (fun s => strainWork Λ F s ^ 2) := by
  obtain ⟨hf,h₀,h₁⟩ := hessian Λ F hw hb hn
  exact ⟨hf,h₀,h₁.le⟩

theorem response_of_lip (hw : admissibleCore w₀ w) (hb : 0 < β) (hn : Λ.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (hl : LipVariance Λ (gibbs Λ w β) r) :
    Response Λ w β 2268 r := by
  intro A
  obtain ⟨hc,h₀,h₁⟩ := hessian_bounds Λ A hw hb hn
  have hN : (0:ℝ) < Λ.card := by exact_mod_cast Finset.card_pos.mpr hn
  exact ⟨hc,h₀,h₁.trans ((mul_le_mul_of_nonneg_left
    (strain_variance hr hl A) (show 0 ≤ β / Λ.card by positivity)).trans_eq (by field_simp))⟩

end Orientation
