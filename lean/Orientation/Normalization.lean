import Orientation.Coercivity
import Orientation.Tails

/-! Normalization with arbitrary exterior data, including hard exclusions. -/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace Orientation

variable {w₀ β : ℝ} {w : Core} (Λ : Region) (F : Strain) (t : ℝ) (s : State)

lemma elastic_nonneg : 0 ≤ elastic Λ F t s :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

lemma penalty_le (hw : admissibleCore w₀ w) (hf : cores Λ w s ≠ ⊤) :
    min (1/2) w₀ * penalty Λ F t s ≤ elastic Λ F t s + (cores Λ w s).toReal := by
  have hm : min (1/2) w₀ ≤ 1/2 := min_le_left _ _
  unfold penalty
  rw [mul_add]
  apply add_le_add
  · nlinarith [mul_le_mul_of_nonneg_right hm (elastic_nonneg Λ F t s)]
  · have hfin := ENNReal.sum_ne_top.mp hf
    unfold cores
    rw [ENNReal.toReal_sum hfin,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f h
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg' _)).trans
      ((ENNReal.ofReal_le_iff_le_toReal (hfin f h)).mp (hw.2.2.2 _))

lemma density_nonneg (w : Core) (β : ℝ) (p : Sample Λ) :
    0 ≤ density Λ w β F t s p := by
  unfold density weight
  split <;> positivity

lemma continuous_density (w : Core) (β : ℝ) (m : Slip Λ) :
    Continuous fun z : Disp Λ => density Λ w β F t s (m,z) := by
  have hel : Continuous fun z : Disp Λ => elastic Λ F t (fill Λ s (m,z)) := by
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    have h := continuous_B Λ s m i
    unfold P dot
    exact (((continuous_const.mul h.fst).add (continuous_const.mul h.snd)).add
      continuous_const).pow 2
  let k := cores Λ w (fill Λ s (m,0))
  change Continuous fun z : Disp Λ => if k = ⊤ then (0:ℝ) else
    exp (-β * (elastic Λ F t (fill Λ s (m,z)) + k.toReal))
  split
  · exact continuous_const
  · exact (continuous_const.mul (hel.add continuous_const)).rexp

lemma measurable_density (w : Core) (β : ℝ) : Measurable (density Λ w β F t s) :=
  measurable_from_prod_countable_right fun m => (continuous_density Λ F t s w β m).measurable

theorem density_upper (hw : admissibleCore w₀ w) (hb : 0 < β) :
    ∃ c K : ℝ, 0 < c ∧ ∀ p : Sample Λ, p.2 ∈ cell Λ →
      density Λ w β F t s p ≤ exp (K - c * ‖p.1‖^2) := by
  obtain ⟨c,K,hc,h⟩ := penalty_lower Λ s F t
  let l := min (1/2) w₀
  have hl : 0 < l := lt_min (by norm_num) hw.1
  refine ⟨β*l*c, β*l*K, by positivity, fun p hp => ?_⟩
  unfold density weight
  split
  · exact exp_nonneg _
  next hf =>
    rw [exp_le_exp]
    have h' := (mul_le_mul_of_nonneg_left (h p hp) hl.le).trans
      (penalty_le Λ F t _ hw hf)
    linarith only [mul_le_mul_of_nonneg_left h' hb.le]

/-- The bounds allow an arbitrary linear exponential tilt, also useful
for differentiating with respect to strain. -/
theorem tilted_moment (hw : admissibleCore w₀ w) (hb : 0 < β) (n : ℕ) (L : ℝ) :
    Integrable (fun p : Sample Λ =>
      density Λ w β F t s p * exp (L * ‖p.1‖) * (1 + ‖p.1‖)^n) (reference Λ) := by
  obtain ⟨c,K,hc,h⟩ := density_upper Λ F t s hw hb
  refine ((slipTail ↥(edges Λ) c K L hc n).comp_fst (volume.restrict (cell Λ))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    apply measurable_from_prod_countable_right
    intro m
    exact (((continuous_density Λ F t s w β m).mul (continuous_const (y := exp (L * ‖m‖)))).mul
      (continuous_const (y := (1 + ‖m‖)^n))).measurable
  · filter_upwards [ae_cell Λ] with p hp
    have hn := density_nonneg Λ F t s w β p
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show K + L * ‖p.1‖ - c * ‖p.1‖ ^ 2 =
          (K - c * ‖p.1‖ ^ 2) + L * ‖p.1‖ by ring, exp_add]
    exact mul_le_mul_of_nonneg_right (h p hp) (exp_nonneg _)

theorem polynomial_moment (hw : admissibleCore w₀ w) (hb : 0 < β) (n : ℕ) :
    Integrable (fun p : Sample Λ =>
      density Λ w β F t s p * (1 + ‖p.1‖)^n) (reference Λ) := by
  simpa using tilted_moment Λ F t s hw hb n 0

theorem integrable_density (hw : admissibleCore w₀ w) (hb : 0 < β) :
    Integrable (density Λ w β F t s) (reference Λ) := by
  simpa using polynomial_moment Λ F t s hw hb 0

theorem mass_pos (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hs : ∀ f, w (q s f) ≠ ⊤) : 0 < mass Λ w β F t s := by
  apply (integral_pos_iff_support_of_nonneg (density_nonneg Λ F t s w β)
    (integrable_density Λ F t s hw hb)).mpr
  let m : Slip Λ := fun e => s.2 e
  apply lt_of_lt_of_le (b := reference Λ ({m} ×ˢ Set.univ))
  · simp [slice_mass]
  apply measure_mono
  rintro ⟨m',z⟩ ⟨hm,_⟩
  change m' = m at hm
  subst m'
  have hslip : (fill Λ s (m,z)).2 = s.2 := by
    funext e
    simp [fill,m]
  have hk : cores Λ w (fill Λ s (m,z)) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro f _
    simpa only [q,hslip] using hs f
  simp only [Function.mem_support, density, weight, hk, ↓reduceIte]
  exact (exp_pos _).ne'

lemma vacuum_allowed (hw : admissibleCore w₀ w) : ∀ f, w (q 0 f) ≠ ⊤ := by
  rintro ⟨x,c⟩
  cases c <;> simp [q,curl,hw.2.1]

theorem normalized (hw : admissibleCore w₀ w) (hb : 0 < β) : Normalized Λ w β := by
  intro A r
  have hm := mass_pos Λ A r 0 hw hb (vacuum_allowed hw)
  refine ⟨?_, polynomial_moment Λ A r 0 hw hb⟩
  unfold Z
  positivity

theorem local_normalized (hw : admissibleCore w₀ w) (hb : 0 < β) (hs : allowed w s) :
    0 < mass Λ w β 0 0 s ∧ Integrable (density Λ w β 0 0 s) (reference Λ) :=
  ⟨mass_pos Λ 0 0 s hw hb hs.2, integrable_density Λ 0 0 s hw hb⟩

end Orientation
