import Orientation.Infinite.Boxes
import Orientation.Infinite.Consistent
import Orientation.Infinite.Draw
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Average the laws for boxes with translated centers. Each test region
eventually lies inside every such box, so the averaged resampling identity
is exact from then on. -/
noncomputable section
open MeasureTheory Filter Topology Real
open scoped ENNReal BoundedContinuousFunction
namespace Orientation.Infinite

variable {w : Core} {w₀ β R : ℝ} {g : State → ℝ}

def trial (Λ : Region) (w : Core) (β : ℝ) := draw Λ w β (Measure.dirac 0)

lemma trial_integral (hw : admissibleCore w₀ w) (hb : 0 < β) (Λ : Region)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) :
    (∫ s, g s ∂trial Λ w β) = gibbs Λ w β g := by
  rw [trial,draw_integral Λ hw hb _ hg hR,integral_dirac]; rfl

lemma gibbs_one (hw : admissibleCore w₀ w) (hb : 0 < β) (Λ : Region) :
    gibbs Λ w β (fun _ => 1) = 1 := by
  simp only [gibbs,resample,mul_one]
  exact div_self (mass_pos Λ 0 0 0 hw hb (vacuum_allowed hw)).ne'

lemma trial_prob (hw : admissibleCore w₀ w) (hb : 0 < β) (Λ : Region) :
    IsProbabilityMeasure (trial Λ w β) :=
  prob_of_one ((trial_integral hw hb Λ (g := fun _ => 1) measurable_const
    (R := 1) (by simp)).trans (gibbs_one hw hb Λ))

def avg (w : Core) (β : ℝ) (n : ℕ) : Measure State :=
  (ENNReal.ofReal (vol n))⁻¹ • ∑ z ∈ D n, trial (box z (2*n)) w β

lemma avg_integral (hw : admissibleCore w₀ w) (hb : 0 < β) (n : ℕ)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) :
    (∫ s, g s ∂avg w β n) = meanBox n (fun z => gibbs (box z (2*n)) w β g) := by
  have hi (z : T) (_ : z ∈ D n) : Integrable g (trial (box z (2*n)) w β) := by
    have := trial_prob hw hb (box z (2*n))
    exact .of_bound hg.aestronglyMeasurable _ (.of_forall hR)
  rw [avg,integral_smul_measure,integral_finsetSum_measure hi,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (vol_pos n).le,smul_eq_mul,inv_mul_eq_div]
  simp only [trial_integral hw hb _ hg hR,meanBox]

lemma avg_prob (hw : admissibleCore w₀ w) (hb : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (avg w β n) := by
  apply prob_of_one
  rw [avg_integral hw hb n measurable_const (R := 1) (by simp)]
  simp only [gibbs_one hw hb,mean_const]

lemma avg_lower (hw : admissibleCore w₀ w) (hb : 0 < β) (n : ℕ)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) {L : ℝ}
    (h : ∀ z ∈ D n, L ≤ gibbs (box z (2*n)) w β g) :
    L ≤ ∫ s, g s ∂avg w β n := by
  rw [avg_integral hw hb n hg hR]
  exact (mean_const n L).ge.trans (mean_mono h)

lemma avg_upper (hw : admissibleCore w₀ w) (hb : 0 < β) (n : ℕ)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) {L : ℝ}
    (h : ∀ z ∈ D n, gibbs (box z (2*n)) w β g ≤ L) :
    (∫ s, g s ∂avg w β n) ≤ L := by
  rw [avg_integral hw hb n hg hR]
  exact (mean_mono (g := fun _ => L) h).trans (mean_const n L).le

lemma avg_move (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) (r : T) :
    Tendsto (fun n => (∫ s, g (shift r s) ∂avg w β n) - ∫ s, g s ∂avg w β n)
      atTop (𝓝 0) := by
  let f := fun n z => gibbs (box z (2*n)) w β g
  have hh (n z) : |f n z| ≤ R := bound_kernel _ hw hb hg hR 0
  refine (mean_move f hh (-r)).congr fun n => ?_
  rw [avg_integral hw hb n hg hR,
    avg_integral hw hb n (g := fun s => g (shift r s)) (hg.comp (cont_shift r).measurable) (fun s => hR _)]
  congr 1
  apply mean_congr
  intro z _
  have ht : Translates (box (z + -r) (2*n)) (box z (2*n)) r := by
    simpa using trans_box (z + -r) r (2*n)
  exact (gibbs_move ht w β g).symm

lemma avg_spec (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) (Λ : Region) :
    ∀ᶠ n in atTop, (∫ s, resample Λ w β s g ∂avg w β n) = ∫ s, g s ∂avg w β n := by
  filter_upwards [bulk_subset Λ] with n hn
  rw [avg_integral hw hb n (meas_kernel Λ w β hg) (bound_kernel Λ hw hb hg hR),
    avg_integral hw hb n hg hR]
  exact mean_congr fun z hz => gibbs_consistent hw hb (hn z hz) hg hR

def WeakLimit (ν : ℕ → Measure State) (μ : Measure State) (l : Filter ℕ) : Prop :=
  ∀ g : State → ℝ, Continuous g → ∀ R, (∀ s, |g s| ≤ R) →
    Tendsto (fun n => ∫ s, g s ∂ν n) l (𝓝 (∫ s, g s ∂μ))

lemma gibbs_limit (hw : admissibleCore w₀ w) (hb : 0 < β)
    {μ : Measure State} [IsProbabilityMeasure μ] {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (H : WeakLimit (avg w β) μ l) :
    DLR μ w β ∧ ∀ z, μ.map (shift z) = μ := by
  constructor
  · apply dlr_of_weak hw hb
    intro Λ _ g hg R hR
    exact tendsto_nhds_unique
      ((H _ (cont_kernel Λ hw hb hg hR) R (bound_kernel Λ hw hb hg.measurable hR)).congr'
        ((avg_spec hw hb hg.measurable hR Λ).filter_mono hl)) (H g hg R hR)
  · intro z
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hR : ∀ s, |f s| ≤ ‖f‖ := fun s => f.norm_coe_le_norm s
    rw [integral_map (cont_shift z).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((H _ (f.continuous.comp (cont_shift z)) _ (fun _ => hR _)).sub (H _ f.continuous _ hR))
      ((avg_move hw hb f.continuous.measurable hR z).mono_left hl))

end Orientation.Infinite
