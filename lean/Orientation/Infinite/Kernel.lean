import Orientation.Infinite.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Local resampling in unreduced coordinates. Hard exclusions are locally constant in the slip coordinates. -/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ENNReal
namespace Orientation.Infinite

instance : BorelSpace State := Prod.borelSpace (α := T → V) (β := Edge → T)
instance (Λ : Region) : BorelSpace (Sample Λ) := Prod.borelSpace (α := Slip Λ) (β := Disp Λ)
instance (Λ : Region) : SFinite (reference Λ) := by unfold reference; infer_instance

lemma cont_u (x : T) : Continuous (fun s => u s x) := by unfold u cart; fun_prop
lemma cont_B (e : Edge) : Continuous (fun s => B s e) :=
  ((cont_u _).sub (cont_u _)).sub ((continuous_of_discreteTopology (f := lat)).comp
    ((continuous_apply e).comp continuous_snd))
lemma cont_q (f : Face) : Continuous (fun s => q s f) := by
  unfold q curl
  split <;> fun_prop
lemma cont_cores (Λ : Region) (w : Core) : Continuous (cores Λ w) :=
  continuous_finsetSum _ fun f _ => continuous_of_discreteTopology.comp (cont_q f)
lemma cont_elastic (Λ : Region) : Continuous (elastic Λ 0 0) := by
  unfold elastic P dot
  have := cont_B
  fun_prop

lemma cont_weight (Λ : Region) (w : Core) (β : ℝ) : Continuous (weight Λ w β 0 0) := by
  let a : T → ℝ := fun z => (w z).toReal
  let b : T → ℝ := fun z => if w z = ⊤ then 0 else 1
  have aux : Continuous fun s => ∏ f ∈ faces Λ, b (q s f) :=
    continuous_finsetProd _ fun f _ => (continuous_of_discreteTopology (f := b)).comp (cont_q f)
  have hs : Continuous fun s => ∑ f ∈ faces Λ, a (q s f) :=
    continuous_finsetSum _ fun f _ => (continuous_of_discreteTopology (f := a)).comp (cont_q f)
  refine (aux.mul ((continuous_const (y := -β)).mul ((cont_elastic Λ).add hs)).rexp).congr ?_
  intro s
  unfold weight
  simp only [Pi.mul_apply,Pi.add_apply]
  split
  next h =>
    have hh := mt ENNReal.sum_ne_top.mpr (not_not.mpr h)
    push Not at hh
    obtain ⟨f,hf,he⟩ := hh
    rw [Finset.prod_eq_zero (f := fun f => b (q s f)) hf (by simp [b,he]),zero_mul]
  next h =>
    have hh := ENNReal.sum_ne_top.mp h
    rw [Finset.prod_eq_one (f := fun f => b (q s f)) (fun f hf => by simp [b,hh f hf]),one_mul,cores,
      ENNReal.toReal_sum hh]

lemma cont_fill (Λ : Region) : Continuous (fun z : State × Sample Λ => fill Λ z.1 z.2) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro x
    split <;> fun_prop
  · apply continuous_pi
    intro e
    split <;> fun_prop

lemma cont_dens (Λ : Region) (w : Core) (β : ℝ) :
    Continuous (fun z : State × Sample Λ => density Λ w β 0 0 z.1 z.2) :=
  (cont_weight Λ w β).comp (cont_fill Λ)

lemma fill_fill (Λ : Region) (s : State) (p r : Sample Λ) :
    fill Λ (fill Λ s p) r = fill Λ s r := by
  ext <;> simp [fill] <;> split <;> simp_all

variable {w₀ β R : ℝ} {w : Core} {g : State → ℝ} (Λ : Region)

lemma int_num (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) (s : State) :
    Integrable (fun p => density Λ w β 0 0 s p * g (fill Λ s p)) (reference Λ) := by
  refine ((integrable_density Λ 0 0 s hw hb).mul_const R).mono' ?_ ?_
  · exact ((measurable_density Λ 0 0 s w β).mul
      (hg.comp ((cont_fill Λ).comp (continuous_const.prodMk continuous_id)).measurable)).aestronglyMeasurable
  · filter_upwards with p
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (density_nonneg _ _ _ _ _ _ _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hR _) (density_nonneg _ _ _ _ _ _ _)

lemma meas_mass (w : Core) (β : ℝ) : Measurable (mass Λ w β 0 0) :=
  (StronglyMeasurable.integral_prod_right' (ν := reference Λ)
    (cont_dens Λ w β).stronglyMeasurable).measurable

lemma meas_kernel (w : Core) (β : ℝ) (hg : Measurable g) :
    Measurable fun s => resample Λ w β s g :=
  (StronglyMeasurable.integral_prod_right' (ν := reference Λ)
    (((cont_dens Λ w β).measurable.mul
    (hg.comp (cont_fill Λ).measurable)).stronglyMeasurable)).measurable.div (meas_mass Λ w β)

lemma bound_kernel (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) (s : State) :
    |resample Λ w β s g| ≤ R := by
  have hp : 0 ≤ mass Λ w β 0 0 s := integral_nonneg (density_nonneg _ _ _ _ _ _)
  unfold resample
  rw [abs_div,abs_of_nonneg hp]
  rcases hp.eq_or_lt with h|h
  · rw [← h,div_zero]; exact (abs_nonneg _).trans (hR s)
  rw [div_le_iff₀ h,mass,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (int_num Λ hw hb hg hR s).norm
      ((integrable_density Λ 0 0 s hw hb).const_mul R) ?_)
  intro p
  dsimp only
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (density_nonneg _ _ _ _ _ _ _),
    Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (hR _) (density_nonneg _ _ _ _ _ _ _)

lemma int_kernel (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hg : Measurable g) (hR : ∀ s, |g s| ≤ R) (μ : Measure State) [IsFiniteMeasure μ] :
    Integrable (fun s => resample Λ w β s g) μ :=
  .of_bound (meas_kernel Λ w β hg).aestronglyMeasurable R
    (.of_forall (bound_kernel Λ hw hb hg hR))

end Orientation.Infinite
