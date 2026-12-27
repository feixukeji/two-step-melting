import Orientation.Reduction

/-! Integrability and positivity of the complex structure factor. -/
noncomputable section
open MeasureTheory Real
namespace Orientation

def axisVec (i : Axis) (r : ℝ) : V := if i = 0 then (r,0) else (0,r)

lemma axis_dot (i : Axis) (r : ℝ) (v : V) : dot (axisVec i r) v = r * coord v i := by
  unfold axisVec coord
  split <;> simp [dot]

def wave (k : V) (f : Face) := phase (dot k (center f))
def waveTest (k : V) (i : Axis) (p : ℂ → ℝ) (f : Face) := axisVec i (p (wave k f))

lemma qHat_re (Λ : Region) (k : V) (z : State) (i : Axis) :
    (qHat Λ k z i).re = faceTest (faces Λ) (waveTest k i Complex.re) z := by
  simp [qHat,faceTest,waveTest,wave,axis_dot,Complex.re_sum]
lemma qHat_im (Λ : Region) (k : V) (z : State) (i : Axis) :
    (qHat Λ k z i).im = faceTest (faces Λ) (waveTest k i Complex.im) z := by
  simp [qHat,faceTest,waveTest,wave,axis_dot,Complex.im_sum]

lemma qHat_zero (Λ : Region) (p : Sample Λ) (i : Axis) :
    qHat Λ 0 (fill Λ 0 p) i = 0 := by
  apply Complex.ext
  · rw [qHat_re,charge_adjoint]
    simp [waveTest,wave,phase,dot,dual]
  · rw [qHat_im,charge_adjoint]
    simp [waveTest,wave,phase,dot,dual]

theorem spectrum_zero (Λ : Region) (w : Core) (β : ℝ) : S Λ (gibbs Λ w β) 0 = 0 := by
  ext i j
  simp [S,cexpect,gibbs,resample,qHat_zero]
  exact Or.inl rfl

variable {w₀ β : ℝ} {w : Core} (Λ : Region) (k : V)

lemma complex_sq (u : ℂ) : ‖u‖^2 = u.re^2 + u.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]

lemma wave_integrable (hw : admissibleCore w₀ w) (hb : 0 < β) (i : Axis) :
    Integrable (fun p => density Λ w β 0 0 0 p * ‖qHat Λ k (fill Λ 0 p) i‖^2) (reference Λ) := by
  simp_rw [complex_sq,qHat_re,qHat_im,mul_add]
  exact ((Controlled.face _ _).moment hw hb 0 0 2).add ((Controlled.face _ _).moment hw hb 0 0 2)

lemma entry_integrable (hw : admissibleCore w₀ w) (hb : 0 < β) (i j : Axis) :
    Integrable (fun p => (density Λ w β 0 0 0 p : ℂ) *
      (qHat Λ k (fill Λ 0 p) i * star (qHat Λ k (fill Λ 0 p) j))) (reference Λ) := by
  refine ((wave_integrable Λ k hw hb i).add (wave_integrable Λ k hw hb j)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    apply measurable_from_prod_countable_right
    intro m
    have he (l : Axis) : Measurable fun z => qHat Λ k (fill Λ 0 (m,z)) l :=
      measurable_const (a := qHat Λ k (fill Λ 0 (m,0)) l)
    exact (Complex.continuous_ofReal.comp (continuous_density Λ 0 0 0 w β m)).measurable.mul ((he i).mul (continuous_star.measurable.comp (he j)))
  · apply Filter.Eventually.of_forall
    intro p
    have hn := density_nonneg Λ 0 0 0 w β p
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,norm_star,Pi.add_apply]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hn
    nlinarith [sq_nonneg (‖qHat Λ k (fill Λ 0 p) i‖-‖qHat Λ k (fill Λ 0 p) j‖)]

lemma complex_gibbs (f : State → ℂ)
    (hf : Integrable (fun p => (density Λ w β 0 0 0 p : ℂ) * f (fill Λ 0 p)) (reference Λ)) :
    cexpect (gibbs Λ w β) f =
      (∫ p, (density Λ w β 0 0 0 p : ℂ) * f (fill Λ 0 p) ∂reference Λ) /
        (mass Λ w β 0 0 0 : ℂ) := by
  have hr := integral_re hf
  have hi := integral_im hf
  simp [RCLike.re_to_complex,RCLike.im_to_complex] at hr hi
  apply Complex.ext
  · rw [Complex.div_ofReal_re,← hr]; rfl
  · rw [Complex.div_ofReal_im,← hi]; rfl

def amplitude (k : V) (ξ : Pol) (Λ : Region) (z : State) :=
  ∑ i, star (ξ i) * qHat Λ k z i

lemma polar_identity (ξ q' : Pol) :
    (∑ i, ∑ j, star (ξ i) * (q' i * star (q' j)) * ξ j) =
      (↑(‖∑ i, star (ξ i) * q' i‖^2) : ℂ) := by
  rw [Complex.sq_norm,← Complex.mul_conj,← Complex.star_def,star_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul,star_star]
  ring

theorem spectrum_form (hw : admissibleCore w₀ w) (hb : 0 < β) (ξ : Pol) :
    (∑ i, ∑ j, star (ξ i) * S Λ (gibbs Λ w β) k i j * ξ j) =
      ((gibbs Λ w β (fun z => ‖amplitude k ξ Λ z‖^2) / Λ.card : ℝ) : ℂ) := by
  let ρ := density Λ w β 0 0 0
  let Q := fun p => qHat Λ k (fill Λ 0 p)
  let G := fun i j p => star (ξ i) * ((ρ p : ℂ) * (Q p i * star (Q p j))) * ξ j
  have hi (i j : Axis) : Integrable (G i j) (reference Λ) :=
    ((entry_integrable Λ k hw hb i j).const_mul _).mul_const _
  have hS (i j : Axis) : star (ξ i) * S Λ (gibbs Λ w β) k i j * ξ j =
      (∫ p, G i j p ∂reference Λ) / (mass Λ w β 0 0 0 : ℂ) / Λ.card := by
    simp only [S, Matrix.of_apply]
    rw [complex_gibbs Λ _ (entry_integrable Λ k hw hb i j)]
    unfold G Q ρ
    rw [integral_mul_const,integral_const_mul]
    ring
  have hp (p : Sample Λ) :
      (∑ i, ∑ j, G i j p) = ↑(ρ p * ‖amplitude k ξ Λ (fill Λ 0 p)‖^2) := by
    rw [Complex.ofReal_mul,amplitude,← polar_identity,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold G Q
    ring
  have hsum (i : Axis) := integral_finsetSum Finset.univ (fun j _ => hi i j)
  simp_rw [hS]
  simp only [← Finset.sum_div,← hsum]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [hp]
  rw [integral_complex_ofReal]
  simp [gibbs,resample,ρ]

theorem spectrum_nonneg (hw : admissibleCore w₀ w) (hb : 0 < β) (ξ : Pol) :
    let r := ∑ i, ∑ j, star (ξ i) * S Λ (gibbs Λ w β) k i j * ξ j
    r.im = 0 ∧ 0 ≤ r.re := by
  rw [spectrum_form Λ k hw hb]
  simp only [Complex.ofReal_im,Complex.ofReal_re,true_and]
  exact div_nonneg (div_nonneg (integral_nonneg fun p => mul_nonneg
    (density_nonneg Λ 0 0 0 w β p) (sq_nonneg _))
    (mass_pos Λ 0 0 0 hw hb (vacuum_allowed hw)).le) (by positivity)

end Orientation
