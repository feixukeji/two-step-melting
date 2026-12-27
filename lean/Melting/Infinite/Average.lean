import Melting.Infinite.Law
import Melting.Infinite.Consistency

noncomputable section
open Orientation MeasureTheory Filter Topology Real
open scoped ENNReal BoundedContinuousFunction
namespace Melting.Infinite
open Orientation.Infinite (D vol vol_pos meanBox mean_mono mean_congr mean_const mean_move
  Translates trans_box bulk_subset)

variable {Λ : Region} {w E β R : ℝ} {g : Config → ℝ}

def trial (Λ : Region) (w E β : ℝ) :=
  (law Λ w E β (Measure.dirac 0)).map canonical

lemma trial_integral (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) :
    (∫ s, g s ∂trial Λ w E β) = expect Λ w E β (g ∘ canonical) := by
  rw [trial,integral_map meas_canonical.aemeasurable hg.aestronglyMeasurable,
    law_integral (g := fun x => g (canonical x)) hΛ hw hE hb _ (hg.comp meas_canonical) (R := R) (fun _ => hR _),integral_dirac]
  rfl

lemma trial_prob (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    IsProbabilityMeasure (trial Λ w E β) := by
  apply prob_of_one
  rw [trial_integral hΛ hw hE hb measurable_const (R := 1) (by simp)]
  exact K_one hΛ hw hE hb 0

def avg (w E β : ℝ) (n : ℕ) : Measure Config :=
  (ENNReal.ofReal (vol n))⁻¹ • ∑ z ∈ D n, trial (box z (2*n)) w E β

lemma avg_integral (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (n : ℕ)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) :
    (∫ s, g s ∂avg w E β n) =
      meanBox n (fun z => expect (box z (2*n)) w E β (g ∘ canonical)) := by
  have hi (z : T) (_ : z ∈ D n) : Integrable g (trial (box z (2*n)) w E β) := by
    have := trial_prob (rect z (2*n)) hw hE hb
    exact .of_bound hg.aestronglyMeasurable _ (.of_forall hR)
  rw [avg,integral_smul_measure,integral_finsetSum_measure hi,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (vol_pos n).le,smul_eq_mul,inv_mul_eq_div]
  simp only [trial_integral (rect _ _) hw hE hb hg hR,meanBox]

lemma avg_prob (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (avg w E β n) := by
  apply prob_of_one
  rw [avg_integral hw hE hb n measurable_const (R := 1) (by simp)]
  exact (mean_congr (g := fun _ => 1) (fun z _ => K_one (rect z (2*n)) hw hE hb 0)).trans
    (mean_const n _)

lemma avg_lower (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (n : ℕ)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) {L : ℝ}
    (h : ∀ z ∈ D n, L ≤ expect (box z (2*n)) w E β (g ∘ canonical)) :
    L ≤ ∫ s, g s ∂avg w E β n := by
  rw [avg_integral hw hE hb n hg hR]
  exact (mean_const n L).ge.trans (mean_mono h)

lemma avg_upper (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (n : ℕ)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) {L : ℝ}
    (h : ∀ z ∈ D n, expect (box z (2*n)) w E β (g ∘ canonical) ≤ L) :
    (∫ s, g s ∂avg w E β n) ≤ L := by
  rw [avg_integral hw hE hb n hg hR]
  exact (mean_mono (g := fun _ => L) h).trans (mean_const n L).le


lemma stable_comp (hs : Stable g) : g ∘ canonical = g := funext fun s => hs _ s

lemma avg_move (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) (r : T) :
    Tendsto (fun n => (∫ s, g (translate r s) ∂avg w E β n) - ∫ s, g s ∂avg w E β n)
      atTop (𝓝 0) := by
  let f := fun n z => expect (box z (2*n)) w E β (g ∘ canonical)
  have hh (n z) : |f n z| ≤ R :=
    bound_K (rect z (2*n)) hw hE hb (hg.comp meas_canonical) (M := R) (fun _ => hR _) 0
  refine (mean_move f hh (-r)).congr fun n => ?_
  rw [avg_integral hw hE hb n hg hR,
    avg_integral hw hE hb n (g := fun s => g (translate r s)) (hg.comp (cont_translate r).measurable)
      (fun s => hR _)]
  congr 1
  apply mean_congr
  intro z _
  have ht : Translates (box (z + -r) (2*n)) (box z (2*n)) r := by
    simpa using trans_box (z + -r) r (2*n)
  change expect _ _ _ _ _ = expect _ _ _ _ ((g ∘ translate r) ∘ canonical)
  rw [show (g ∘ translate r) ∘ canonical = (g ∘ canonical) ∘ translate r from
    funext fun s => congrArg g (tr_can r s)]
  exact (expect_move ht w E β _).symm

lemma avg_spec (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) (hs : Stable g) (hΛ : IsBox Λ) :
    ∀ᶠ n in atTop, (∫ s, K Λ w E β s g ∂avg w E β n) = ∫ s, g s ∂avg w E β n := by
  filter_upwards [bulk_subset Λ] with n hn
  rw [avg_integral hw hE hb n (meas_K Λ w E β hg) (bound_K hΛ hw hE hb hg hR),
    avg_integral hw hE hb n hg hR,stable_comp hs,stable_comp (stable_K hΛ w E β hs)]
  exact mean_congr fun z hz => consistent (hn z hz) hΛ (rect _ _) hw hE hb hg hR hs

def WeakLimit (ν : ℕ → Measure Config) (μ : Measure Config) (l : Filter ℕ) : Prop :=
  ∀ g : Config → ℝ, Continuous g → ∀ R, (∀ s, |g s| ≤ R) →
    Tendsto (fun n => ∫ s, g s ∂ν n) l (𝓝 (∫ s, g s ∂μ))

lemma gibbs_limit (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    {μ : Measure Config} [IsProbabilityMeasure μ] {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (H : WeakLimit (avg w E β) μ l) :
    Gibbs w E β (μ.map canonical) ∧ TI (μ.map canonical) := by
  constructor
  · apply gibbs_of_weak hw hE hb
    intro Λ hΛ g hs hg R hR
    exact tendsto_nhds_unique
      ((H _ (cont_K hΛ hw hE hb hg hR) R (bound_K hΛ hw hE hb hg.measurable hR)).congr'
        ((avg_spec hw hE hb hg.measurable hR hs hΛ).filter_mono hl)) (H g hg R hR)
  · apply ti_can
    intro z
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hR : ∀ s, |f s| ≤ ‖f‖ := fun s => f.norm_coe_le_norm s
    rw [integral_map (cont_translate z).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((H _ (f.continuous.comp (cont_translate z)) _ (fun _ => hR _)).sub (H _ f.continuous _ hR))
      ((avg_move hw hE hb f.continuous.measurable hR z).mono_left hl))

end Melting.Infinite
