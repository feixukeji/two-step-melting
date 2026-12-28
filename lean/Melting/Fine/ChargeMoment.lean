import Melting.Fine.TranslateCharge

/-! A variational lower estimate for a translated charge test. -/
noncomputable section
open Orientation Real MeasureTheory Finset ProbabilityTheory Filter
open scoped Topology
namespace Melting.Fine.Strain
variable {Λ : Region} {w β r B : ℝ} {H : Edge → ℝ}

def gen (h : Face → V) (Λ : Region) (w β : ℝ) :=
  mgf (probe h Λ w β) (ensemble Λ (quadratic w) β)

lemma gen_eq (h : Face → V) (s : ℝ) :
    gen h Λ w β s = ∫ p, law Λ w β p * exp (s * probe h Λ w β p) ∂reference Λ := by
  rw [gen,mgf,integral_ensemble]

lemma gen_zero (h : Face → V) :
    gen h Λ w β 0 = mass Λ (quadratic w) β 0 0 0 := by
  simp [gen_eq,mass,law]

lemma gen_even (hw : 0 < w) (h : Face → V) (s : ℝ) :
    gen h Λ w β (-s) = gen h Λ w β s := by
  rw [gen_eq,gen_eq]
  have he (p : Sample Λ) : probe h Λ w β (-p) = -probe h Λ w β p := by
    have hn (x) : lat (-x) = -lat x := by simpa using lat_sub 0 x
    have hd (x y : V) : dot x (-y) = -dot x y := by simp [dot]; ring
    simp [probe,faceTest,state,q_inv,hn,hd,sum_neg_distrib]
  rw [← gauge_inversion (fun p => law Λ w β p * exp (s * probe h Λ w β p))
    (by intro m z; simp [law,gauge_density,probe,faceTest,state,gauge_q])]
  simp only [he,law,density_inv (admissible_quadratic hw),mul_neg,neg_mul]

lemma gen_second (hw : 0 < w) (hb : 0 < β) (h : Face → V) :
    ContDiff ℝ 2 (gen h Λ w β) ∧
    deriv (deriv (gen h Λ w β)) 0 =
      (2*β*w)^2 * (moment Λ w β h * mass Λ (quadratic w) β 0 0 0) := by
  have hall : interior (integrableExpSet (probe h Λ w β) (ensemble Λ (quadratic w) β)) =
      Set.univ := by
    apply interior_eq_univ.mpr
    apply Set.eq_univ_of_forall
    intro s
    change Integrable _ (ensemble Λ (quadratic w) β)
    rw [ensemble,integrable_withDensity_iff
      (measurable_density Λ 0 0 0 (quadratic w) β).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (density_nonneg Λ 0 0 0 (quadratic w) β _)]
    simpa only [mul_comm] using tilted_int h hw hb Λ s
  have han : AnalyticOnNhd ℝ (gen h Λ w β) Set.univ := by
    rw [← hall]; exact analyticOnNhd_mgf
  have h₀ : 0 ∈ interior (integrableExpSet (probe h Λ w β) (ensemble Λ (quadratic w) β)) :=
    hall.symm ▸ Set.mem_univ _
  refine ⟨han.contDiff,?_⟩
  have hh := iteratedDeriv_mgf_zero h₀ 2
  rw [iteratedDeriv_succ,iteratedDeriv_one,integral_ensemble] at hh
  rw [gen,hh,moment,avg,gibbs,resample,div_mul_cancel₀ _
    (mass_pos Λ 0 0 0 (admissible_quadratic hw) hb (vacuum_allowed (admissible_quadratic hw))).ne',
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp [probe,state]; ring)

lemma compare_gen (hw : 0 < w) (hb : 0 < β) (h : Face → V) (s : ℝ) :
    diagonalZ H h Λ w β s / diagonalZ H h Λ w β 0 ≤
      exp (-(β*w*hSum h Λ)*s^2) * gen h Λ w β s / gen h Λ w β 0 := by
  have he (a : ℝ) :
      part (reference Λ) (inject Λ) (initial H h Λ w β) (addRot H Λ a) =
      exp (-(β*w*hSum h Λ)*a^2)*gen h Λ w β a := by
    simp only [part,initial_weight H h hw,integral_const_mul,gen_eq]
  have h₀ : addRot H Λ 0 = 0 := by simp [addRot]
  have hi := init_int H h hw hb Λ 0
  rw [h₀] at hi
  have hh := compare (reference_law Λ) (inject_meas Λ) (inject_zero Λ) _ _
    (form_comparison H h hw hb) hi (init_int H h hw hb Λ s)
  rw [← h₀,he,he] at hh
  simpa only [diagonalZ,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero,one_mul] using hh

def penalty (Λ : Region) (w β r B : ℝ) (H : Edge → ℝ) (h : Face → V) :=
  2*β*w*defectSum H h Λ + curvature r * budget Λ B

lemma gen_pair (hw : 0 < w) (hb : 0 < β) (hr : Small r) (he : π*r = rate w β)
    (hs : Smooth H B) (h : Face → V) (Λ : Region) (s : ℝ) :
    1 - penalty Λ w β r B H h*s^2 ≤
      exp (-(β*w*hSum h Λ)*s^2)*gen h Λ w β s / gen h Λ w β 0 := by
  have h₁ := compare_gen (Λ := Λ) (H := H) hw hb h s
  have h₂ := compare_gen (Λ := Λ) (H := H) hw hb h (-s)
  rw [gen_even hw,neg_sq] at h₂
  have h₀ : 0 < diagonalZ H h Λ w β 0 := part_pos _ (diag_int H h hw hb _ _)
  let x := 2*β*w*defectSum H h Λ*s^2
  let y := curvature r*s^2*budget Λ B
  have hn := mul_nonneg (mul_nonneg (curvature_nonneg r) (sq_nonneg s)) (budget_nn Λ B)
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg (by positivity) (defect_nn _ _ _)) (sq_nonneg _)
  have h₃ : 2*(exp (-x)*(1-y)) ≤
      diagonalZ H h Λ w β s / diagonalZ H h Λ w β 0 +
      diagonalZ H h Λ w β (-s) / diagonalZ H h Λ w β 0 := by
    rw [← add_div,le_div_iff₀ h₀]
    have hu := hr.scale
    rw [he] at hu
    simp only [diagonal_eval H h hw hb hu,neg_sq,zero_pow (by decide : 2 ≠ 0),mul_zero,
      exp_zero,one_mul,zero_smul,neg_mul,← he]
    have ht := mul_le_mul_of_nonneg_left (rotation_total hr hs Λ s)
      (mul_nonneg (exp_nonneg (-x))
        (pow_nonneg (level_pos (mul_pos pi_pos hr.pos)).le (edges Λ).card))
    unfold x y at *
    linarith only [ht]
  have hf : 1-(x+y) ≤ exp (-x)*(1-y) := by
    have hh := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    change 0 ≤ y at hn
    linarith only [add_one_le_exp (-x),mul_le_mul_of_nonneg_right hh hn]
  rw [show penalty Λ w β r B H h*s^2 = x+y by unfold penalty x y; ring]
  linarith only [h₁,h₂,h₃,hf]

private lemma quadratic_lower {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hz : 0 < f 0)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 1-c*s^2 ≤ exp (-a*s^2)*f s/f 0) :
    2*((a-2*c)*f 0) ≤ deriv (deriv f) 0 := by
  have ht : ∀ᶠ s : ℝ in 𝓝 0, (a+c)*s^2 < 1 :=
    (show Continuous (fun s : ℝ => (a+c)*s^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have hm : ∀ᶠ s in 𝓝 (0:ℝ), -f s ≤ -f 0 + (-(a-2*c)*f 0)*s^2 := by
    filter_upwards [ht] with s hs
    have he := (le_div_iff₀ hz).mp (h s)
    rw [neg_mul,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)] at he
    have h₀ : 0 ≤ 1-c*s^2 := by nlinarith
    have h₁ : 0 ≤ 1-a*s^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (a*s^2)) (mul_nonneg h₀ hz.le)
    linarith only [hh.trans he,mul_nonneg (mul_nonneg (mul_nonneg hc hz.le) (sq_nonneg s)) h₁]
  have h' := second_upper (f := -f) hf.neg hm
  rw [show deriv (-f) = -deriv f from funext fun _ => deriv.neg,deriv.neg] at h'
  linarith

theorem charge_lower (hw : 0 < w) (hb : 0 < β) (hr : Small r) (he : π*r = rate w β)
    (hs : Smooth H B) (h : Face → V) (Λ : Region) :
    β*w*hSum h Λ - 2*penalty Λ w β r B H h ≤ 2*(β*w)^2 * moment Λ w β h := by
  obtain ⟨hd,hd'⟩ := gen_second (Λ := Λ) hw hb h
  have hz : 0 < gen h Λ w β 0 := by
    rw [gen_zero]
    exact mass_pos Λ 0 0 0 (admissible_quadratic hw) hb (vacuum_allowed (admissible_quadratic hw))
  have hc : 0 ≤ penalty Λ w β r B H h :=
    add_nonneg (mul_nonneg (by positivity) (defect_nn _ _ _))
      (mul_nonneg (curvature_nonneg _) (budget_nn _ _))
  have hh := quadratic_lower hd hz (mul_nonneg (mul_pos hb hw).le (hSum_nn _ _)) hc
    (gen_pair hw hb hr he hs h Λ)
  rw [hd',gen_zero] at hh
  rw [gen_zero] at hz
  apply le_of_mul_le_mul_right _ hz
  linarith only [hh]

end Melting.Fine.Strain
