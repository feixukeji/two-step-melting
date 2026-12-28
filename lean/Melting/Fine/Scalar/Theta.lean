import Melting.Fine.Scalar.Schwarz
import Melting.Fine.Scalar.Partition
import Melting.Fine.Curvature
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The small bond factor and its analytic translates. -/
noncomputable section
open Orientation Real Finset MeasureTheory Metric
open Melting.Hot (unitPhase taxi phase_norm)
namespace Melting.Fine.Scalar.Gas
open Strain (coeff₂ cast series₂ price)

structure Thin (r L : ℝ) : Prop where
  pos : 0 < r
  scale : 2*r ≤ π
  range : 4*r ≤ 1
  big : 1 < L
  tail : price r * L ≤ small

variable {r L : ℝ}

def mode (r : ℝ) (x y : V) (n : T) : ℂ :=
  if n = 0 then 0 else (coeff₂ r n:ℂ) * unitPhase (dot (cast n) x) *
    (exp (-2*π*dot (cast n) y) : ℝ)
def kernel (r : ℝ) (x y : V) := ∑' n, mode r x y n

def major (r : ℝ) (n : T) := exp (1-π/(2*r))*exp (-taxi (n,0))
lemma major_sum (r : ℝ) : Summable (major r) ∧ ∑' n, major r n ≤ price r := by
  let i : T → Hot.Label := fun n => (n,0)
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.fst h
  have hs := Hot.summable_taxi.mul_left (exp (1-π/(2*r)))
  have hh := hs.comp_injective hi
  refine ⟨hh,?_⟩
  rw [Strain.price,Hot.totalTaxi,← tsum_mul_left]
  exact hh.tsum_le_tsum_of_inj i hi (fun _ _ => by positivity) (fun _ => le_rfl) hs

lemma Thin.mode_bound (h : Thin r L) (x y : V) (hy : ‖y‖ ≤ 1) (n : T) :
    ‖mode r x y n‖ ≤ major r n := by
  by_cases hn : n = 0
  · rw [mode,ite_eq_left hn,norm_zero]; unfold major; positivity
  have hr := h.pos
  have hb := Upper.pair_bound n y
  have he : |dot (cast n) y| ≤ Upper.length n :=
    hb.trans (mul_le_of_le_one_right (Upper.length_nn n) hy)
  have hx : 2*π ≤ π/(2*r) := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [mul_le_mul_of_nonneg_left h.range pi_pos.le])
  have hs := Hot.unmarked_bound (show 0 < 2*r by positivity) h.scale
    (n,0) (by simp [hn])
  apply le_trans _ hs
  rw [mode,ite_eq_right hn,norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    abs_of_pos (show 0 < coeff₂ r n by unfold coeff₂ Hot.coeff; positivity)]
  simp only [coeff₂,Hot.threeCoeff,Hot.coeff,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,
    sub_zero,← exp_add,exp_le_exp,neg_div]
  have hh := mul_le_mul_of_nonneg_right hx (Upper.length_nn n)
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp he).1 pi_pos.le
  rw [show π/r = 2*(π/(2*r)) by field_simp]
  unfold Upper.length at hh ht
  linarith only [hh,ht]

lemma Thin.bound (h : Thin r L) (x y : V) (hy : ‖y‖ ≤ 1) : ‖kernel r x y‖ ≤ price r := by
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h.mode_bound x y hy)
    (major_sum r).1
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (h.mode_bound x y hy) (major_sum r).1).trans (major_sum r).2)

lemma mode_translate (r : ℝ) (x y v : V) (n : T) (z : ℂ) :
    mode r (x+z.re • v) (y+z.im • v) n =
      mode r x y n * Complex.exp (z * ((2*π*dot (cast n) v:ℝ):ℂ) * Complex.I) := by
  by_cases hn : n = 0
  · simp [mode,hn]
  simp only [mode,ite_eq_right hn,unitPhase,Complex.ofReal_exp,mul_assoc]
  congr 1
  simp only [← Complex.exp_add]
  congr 1
  simp [dot]
  conv_rhs => rw [← Complex.re_add_im z]
  ring_nf
  simp only [Complex.I_sq]; ring

lemma Thin.holo (h : Thin r L) (x y v : V) {U : Set ℂ} (ho : IsOpen U)
    (hb : ∀ z ∈ U, ‖y+z.im • v‖ ≤ 1) :
    DifferentiableOn ℂ (fun z : ℂ => kernel r (x+z.re • v) (y+z.im • v)) U := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n (z : ℂ) => mode r (x+z.re • v) (y+z.im • v) n) (major_sum r).1 _ ho
    (fun i z hz => h.mode_bound _ _ (hb z hz) i)
  intro n
  simp_rw [mode_translate]
  fun_prop

lemma kernel_meas (r : ℝ) (y : V) : Measurable (fun x => kernel r x y) := by
  apply Measurable.tsum (f := fun n x => mode r x y n)
  intro n
  unfold mode unitPhase dot
  split <;> fun_prop

lemma Thin.real_kernel (h : Thin r L) (x : V) :
    1 + kernel r x 0 = ((Strain.kernel (π*r) x / ((1/r^(1/2:ℝ))^2):ℝ):ℂ) := by
  have hh := Strain.series₂_eq h.pos (show r ≤ π by linarith [h.pos,h.scale]) x
  have he : 1 + kernel r x 0 = series₂ r x := by
    rw [Strain.series₂,hh.1.tsum_eq_add_tsum_ite 0]
    have h₀ : Strain.term₂ r x 0 = 1 := by simp [Strain.term₂,coeff₂,Hot.coeff,Strain.cast,dot]
    rw [h₀,kernel]
    congr 1
    exact tsum_congr fun n => by simp [mode,Strain.term₂,dot]
  rw [he,Complex.ofReal_div,hh.2,Upper.pref_real h.pos,
    Complex.ofReal_pow,mul_div_cancel_left₀ _ (by
      exact_mod_cast (show ((1/r^(1/2:ℝ))^2) ≠ 0 by have := h.pos; positivity))]

lemma Thin.periodic (h : Thin r L) (x : V) (m : T) :
    kernel r (x + cast m) 0 = kernel r x 0 := by
  apply add_left_cancel (a := (1:ℂ))
  rw [h.real_kernel,h.real_kernel,Strain.periodic]

end Melting.Fine.Scalar.Gas
