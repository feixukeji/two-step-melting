import Orientation.Infinite.State
import Orientation.Waves
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The finite Fourier polynomial uses both face labels at each lattice site.
Its coefficient at x is the covariance times the fraction of sites that
remain in the window after translation by x. -/
noncomputable section
open MeasureTheory Filter Topology Real
open scoped ENNReal
namespace Orientation.Infinite

instance bz_finite : IsFiniteMeasure (volume.restrict bz) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)) (isCompact_Icc.prod isCompact_Icc).measure_lt_top

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase,add_mul,Complex.exp_add]

lemma phase_neg (x : ℝ) : phase (-x) = star (phase x) := by
  simp [phase,← Complex.exp_conj]

@[simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_period (m : ℤ) : phase (2*π*m) = 1 := by
  unfold phase
  push_cast
  rw [show 2*(π:ℂ)*m*Complex.I = m*(2*π*Complex.I) by ring,Complex.exp_int_mul_two_pi_mul_I]

def chi (θ : V) (x : T) := phase (dot θ (x.1,x.2))

lemma chi_cont (x : T) : Continuous fun θ => chi θ x := by unfold chi phase dot; fun_prop
@[simp] lemma norm_chi (θ : V) (x : T) : ‖chi θ x‖ = 1 := norm_phase _

lemma chi_sub (θ : V) (x y : T) : chi θ (x-y) = chi θ x * star (chi θ y) := by
  unfold chi
  rw [← phase_neg,← phase_add]
  congr 1
  simp [dot]; ring

lemma chi_period (θ : V) (x : T) (m n : ℤ) :
    chi (θ+(2*π*m,2*π*n)) x = chi θ x := by
  unfold chi dot
  simp only [Prod.fst_add,Prod.snd_add]
  rw [show (θ.1+2*π*m)*x.1 + (θ.2+2*π*n)*x.2 =
    θ.1*x.1 + θ.2*x.2 + 2*π*((m*x.1+n*x.2 : ℤ) : ℝ) by push_cast; ring,
    phase_add,phase_period,mul_one]

lemma phase_int (m : ℤ) :
    (∫ t in Set.Ico (-π) π, phase (t*m)) = if m = 0 then 2*(π:ℂ) else 0 := by
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  split
  next h => simp [h,intervalIntegral.integral_const]; ring
  next h =>
    have eq (t : ℝ) : phase (t*m) = Complex.exp ((m*Complex.I)*t) := by
      unfold phase; push_cast; ring_nf
    have hx : phase (π*m) = phase (-π*m) := by
      conv_lhs => rw [show π*(m:ℝ) = -π*m+2*π*m by ring,phase_add,phase_period,mul_one]
    simp_rw [eq] at hx ⊢
    rw [integral_exp_mul_complex (by exact mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero),
      ← hx,sub_self,zero_div]

lemma chi_int (x : T) :
    (∫ θ in bz, chi θ x) = if x = 0 then (2*(π:ℂ))^2 else 0 := by
  simp only [chi,dot,phase_add]
  rw [show (volume : Measure V) = volume.prod volume from rfl,bz,
    setIntegral_prod_mul (fun t => phase (t*x.1)) (fun t => phase (t*x.2)),phase_int,phase_int]
  simp [Prod.ext_iff,pow_two]
  split_ifs <;> simp_all

def coeff (x : T) (F : V → ℂ) := (∫ θ in bz, star (chi θ x) * F θ)/(2*(π:ℂ))^2

lemma chi_orth (x y : T) (z : ℂ) :
    (∫ θ in bz, star (chi θ x) * (chi θ y * z)) =
      if y = x then (2*(π:ℂ))^2*z else 0 := by
  have he (θ : V) : star (chi θ x) * (chi θ y*z) = chi θ (y-x) * z := by
    rw [chi_sub]; ring
  simp_rw [he]
  rw [integral_mul_const,chi_int]
  simp only [sub_eq_zero]
  split <;> simp

abbrev cov (μ : Measure State) (x : T) (i j : Channel) : ℂ :=
  ↑(∫ s, channelQ x i s * channelQ 0 j s ∂μ)

def raw (μ : Measure State) (n : ℕ) : Spectral :=
  fun θ => Matrix.of fun i j =>
    (∑ y ∈ D n, ∑ z ∈ D n, chi θ (z-y)*cov μ (z-y) i j) / (vol n:ℂ)

lemma raw_cont (μ : Measure State) (n : ℕ) (i j : Channel) :
    Continuous fun θ => raw μ n θ i j := by
  simp only [raw,Matrix.of_apply]
  have := chi_cont
  fun_prop

lemma raw_period (μ : Measure State) (n : ℕ) (θ : V) (a b : ℤ) :
    raw μ n (θ+(2*π*a,2*π*b)) = raw μ n θ := by
  ext i j : 1
  simp only [raw,Matrix.of_apply,chi_period]

def overlap (x : T) (n : ℕ) := meanBox n (fun y => if y+x ∈ D n then 1 else 0)

lemma overlap_lim (x : T) : Tendsto (overlap x) atTop (𝓝 1) := by
  let F := fun n (y : T) => if y ∈ D n then (1:ℝ) else 0
  have h := (mean_move F (R := 1) (by intros; unfold F; split <;> simp) x).add_const 1
  rw [zero_add] at h
  refine h.congr fun n => ?_
  have he : meanBox n (F n) = 1 :=
    (mean_congr (g := fun _ => 1) (fun y hy => by simp [F,hy])).trans (mean_const _ _)
  rw [he,sub_add_cancel]
  rfl

lemma raw_coeff (μ : Measure State) (n : ℕ) (x : T) (i j : Channel) :
    coeff x (fun θ => raw μ n θ i j) = (overlap x n:ℂ)*cov μ x i j := by
  let F := fun y z θ => star (chi θ x)*(chi θ (z-y)*cov μ (z-y) i j)
  have hi (y z : T) : Integrable (F y z) (volume.restrict bz) := by
    have hm : Continuous (F y z) := (chi_cont x).star.mul ((chi_cont _).mul continuous_const)
    exact .of_bound hm.measurable.aestronglyMeasurable ‖cov μ (z-y) i j‖
      (.of_forall fun θ => by simp [F])
  have he (y : T) : (∫ θ in bz, ∑ z ∈ D n, F y z θ) =
      ((if y+x ∈ D n then (1:ℝ) else 0):ℂ) * ((2*(π:ℂ))^2*cov μ x i j) := by
    rw [integral_finsetSum _ (fun z _ => hi y z)]
    simp only [F,chi_orth,sub_eq_iff_eq_add,add_comm x y]
    rw [Finset.sum_ite_eq']
    split <;> simp
  simp only [coeff,raw,Matrix.of_apply,← mul_div_assoc,Finset.mul_sum]
  rw [integral_div,integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun z _ => hi y z))]
  change (∑ y ∈ D n, ∫ θ in bz, ∑ z ∈ D n, F y z θ) / (vol n:ℂ) / _ = _
  simp_rw [he]
  rw [← Finset.sum_mul,overlap,meanBox,Complex.ofReal_div,Complex.ofReal_sum]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hv : (vol n:ℂ) ≠ 0 := by exact_mod_cast (vol_pos n).ne'
  field_simp
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp

lemma raw_coeff_lim (μ : Measure State) (x : T) (i j : Channel) :
    Tendsto (fun n => coeff x (fun θ => raw μ n θ i j)) atTop (𝓝 (cov μ x i j)) := by
  simp_rw [raw_coeff]
  simpa using ((Complex.continuous_ofReal.tendsto _).comp (overlap_lim x)).mul_const (cov μ x i j)

end Orientation.Infinite
