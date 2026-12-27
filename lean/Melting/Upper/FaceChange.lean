import Melting.Upper.TiltQuadratic

/-! The real first-order term is separated from the small remainder
before summation over faces. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

lemma re_sub (x y : CV) : realPart (x-y) = realPart x-realPart y := by
  ext <;> simp [realPart]
lemma im_sub (x y : CV) : imaginary (x-y) = imaginary x-imaginary y := by
  ext <;> simp [imaginary]
@[simp] lemma re_lift (x : V) : realPart (liftR x) = x := by simp [realPart,liftR]
@[simp] lemma im_lift (x : V) : imaginary (liftR x) = 0 := by simp [imaginary,liftR]
lemma proj_split (q : CV) : q - proj q = Complex.I • liftR (imaginary q) := by
  exact sub_eq_iff_eq_add.mpr ((line_I q).symm.trans (add_comm _ _))
lemma re_avg (n : ℕ) (x : CV) : realPart (average n x) = (n:ℝ)⁻¹ • realPart x := by
  ext <;> simp [realPart,average,Complex.real_smul]
lemma re_scale (a : ℝ) (x : CV) : realPart ((a:ℂ) • x) = a • realPart x := by
  ext <;> simp [realPart]
lemma re_delta (n : ℕ) (x y : CV) :
    ‖realPart (average n x) - realPart (average n y)‖ = ‖realPart (x-y)‖/n := by
  rw [re_avg,re_avg,re_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),div_eq_inv_mul]
lemma avg_dist (n : ℕ) (x y : CV) : ‖average n x - average n y‖ = ‖x-y‖/n := by
  rw [average,average,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),div_eq_inv_mul]

lemma tiltSecond_pos (K : ℝ) : 0 < tiltSecond K := by
  have := tilt_pos K
  exact div_pos (by positivity) (chart_pos K)
lemma ampSecond_nonneg (K : ℝ) : 0 ≤ ampSecond K := by
  have := chartCost_nonneg K
  have h := chart_pos K
  unfold ampSecond; positivity

variable {κ K : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K)

lemma real_tilt_quadratic {q : CV} (hq : ‖imaginary q‖ ≤ width K) :
    ‖realPart (tilt hk hu q) - inverseMean hk (realPart q)‖ ≤
      tiltSecond K * ‖imaginary q‖^2 := by
  let c := (chart_exists hk hu (inverseMean hk (realPart q))).some
  change ‖realPart (c.h (q - liftR (mean κ (inverseMean hk (realPart q))))) - _‖ ≤ _
  rw [inverse_mean,show liftR (realPart q) = proj q from rfl,proj_split]
  exact c.tilt_cost (by unfold width at hq; linarith [chart_pos K])

lemma amp_imag {q : CV} (hq : ‖imaginary q‖ ≤ width K) :
    ‖(globalChart hk hu q).2.2‖ ≤ amp κ (inverseMean hk (realPart q)) *
      exp (ampSecond K * ‖imaginary q‖^2) := by
  let c := (chart_exists hk hu (inverseMean hk (realPart q))).some
  have h := c.amp_cost (v := imaginary q) (by unfold width at hq; linarith [chart_pos K])
  change ‖c.a (q - liftR (mean κ (inverseMean hk (realPart q))))‖ ≤ _
  rw [inverse_mean,show liftR (realPart q) = proj q from rfl,proj_split,mul_comm]
  have hp := (ampMin_pos K).trans_le (amp_lower hk hu (inverseMean hk (realPart q)))
  rwa [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp] at h

include hu in
lemma amp_real {x y : V} (h : ‖x-y‖ ≤ chartRadius K) :
    amp κ (inverseMean hk x) ≤ amp κ (inverseMean hk y) * exp (chartCost K * ‖x-y‖) := by
  obtain ⟨c⟩ := chart_exists hk hu (inverseMean hk y)
  obtain ⟨v,_,hm,_,ha⟩ := c.real (x-y) h
  rw [inverse_mean,add_sub_cancel] at hm
  have he := mean_injective hk (hm.trans (inverse_mean hk x).symm)
  have hh := c.amplitude (liftR (x-y)) (by rwa [norm_liftR])
  rw [ha,he,norm_liftR,← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hh
  have hp := (ampMin_pos K).trans_le (amp_lower hk hu (inverseMean hk y))
  rw [mul_comm,← div_le_iff₀ hp]
  linarith only [(le_abs_self _).trans hh,add_one_le_exp (chartCost K*‖x-y‖)]

variable {n : ℕ} {x : V} {q : CV}

lemma face_bounds (hn : 0 < n) (hh : ‖q - liftR x‖ ≤ 2) (hw : 2/(n:ℝ) ≤ width K) :
    let H := tilt hk hu (average n q) - tilt hk hu (average n (liftR x))
    ‖H‖ ≤ 2*tiltCost K/n * ‖q-liftR x‖ ∧
    ‖realPart H‖ ≤ 2*tiltCost K/n * ‖realPart (q-liftR x)‖ +
      tiltSecond K * ‖q-liftR x‖^2 ∧
    ‖amplitude hk hu n q‖ ≤ ‖amplitude hk hu n (liftR x)‖ *
      exp (chartCost K * ‖realPart (q-liftR x)‖ + ampSecond K * ‖q-liftR x‖^2) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq : ‖imaginary (average n q)‖ ≤ width K := by
    rw [avg_imag]
    exact (div_le_div_of_nonneg_right ((imaginary_le q x).trans hh)
      (Nat.cast_nonneg _)).trans hw
  have hx : ‖imaginary (average n (liftR x))‖ ≤ width K := by
    rw [avg_lift,im_lift,norm_zero]; exact (width_pos K).le
  have hm : ‖imaginary (average n q)‖ ≤ ‖q-liftR x‖ := by
    rw [avg_imag]
    exact (div_le_self (norm_nonneg _) hn').trans (imaginary_le _ _)
  have hd := pow_le_pow_left₀ (norm_nonneg _) hm 2
  refine ⟨?_,?_,?_⟩
  · have h := tilt_lipschitz hk hu hq hx
    rwa [avg_dist,← mul_div_assoc,← div_mul_eq_mul_div] at h
  · let y := realPart (average n q)
    have h0 : ‖imaginary (liftR y)‖ ≤ width K := by rw [im_lift,norm_zero]; exact (width_pos K).le
    have ht := tilt_lipschitz hk hu h0 hx
    rw [avg_lift,tilt_real,tilt_real,← liftR_sub,norm_liftR,← liftR_sub,norm_liftR] at ht
    have hy : ‖y - (n:ℝ)⁻¹ • x‖ = ‖realPart (q-liftR x)‖ / n := by
      simpa only [y,avg_lift,re_lift] using re_delta n q (liftR x)
    rw [hy,← mul_div_assoc,← div_mul_eq_mul_div] at ht
    rw [re_sub,avg_lift,tilt_real,re_lift,add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (inverseMean hk y) _).trans
      (add_le_add ((real_tilt_quadratic hk hu hq).trans
        (mul_le_mul_of_nonneg_left hd (tiltSecond_pos K).le)) ht)
  · have he : ‖realPart (average n q)-realPart (average n (liftR x))‖ ≤ chartRadius K := by
      rw [re_delta]
      apply (div_le_div_of_nonneg_right ((re_norm _).trans hh) (Nat.cast_nonneg _)).trans
      unfold width at hw
      linarith [chart_pos K]
    have ht := amp_real hk hu he
    rw [re_delta,avg_lift,re_lift] at ht
    rw [amplitude,amplitude,avg_lift,globalChart_real,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ((ampMin_pos _).trans_le (amp_lower hk hu _))]
    have hp := (ampMin_pos _).trans_le (amp_lower hk hu ((inverseMean hk ((n:ℝ)⁻¹ • x))))
    apply ((amp_imag hk hu hq).trans (mul_le_mul_of_nonneg_right ht (exp_nonneg _))).trans
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_monotone (add_le_add
      (mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) hn') (chartCost_nonneg _))
      (mul_le_mul_of_nonneg_left hd (ampSecond_nonneg _)))) hp.le

end Melting.Upper
