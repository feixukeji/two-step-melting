import Melting.Upper.Gap
import Melting.Upper.ComplexTilt
import Orientation.Infinite.Fourier

/-! Fourier inversion and exponential tilting of the actual lattice convolution. -/
noncomputable section
open Orientation Orientation.Infinite MeasureTheory Real
namespace Melting.Upper

def vec (i : T) : V := (i.1,i.2)
def disp (μ : V) (i : T) := vec i - μ
def shiftArg (μ : V) (n : ℕ) (b : T) := (n:ℝ) • μ - vec b

def conv (p : T → ℝ) : ℕ → T → ℝ
  | 0, b => if b = 0 then 1 else 0
  | n+1, b => ∑' i, p i * conv p n (b-i)

theorem conv_le {p : T → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (n : ℕ) (b : T) :
    |conv p n b| ≤ 1 := by
  induction n generalizing b with
  | zero => simp [conv]; split <;> simp
  | succ n ih =>
    have hb (i : T) : ‖p i * conv p n (b-i)‖ ≤ p i := by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp i)]
      exact mul_le_of_le_one_right (hp i) (ih _)
    rw [conv,← Real.norm_eq_abs]
    exact (hs.summable.of_norm_bounded hb).hasSum.norm_le_of_bounded hs hb

/-- Holds also without positivity or summability since the constant factors
pulled through the unconditional sums are independent of the summation variable. -/
theorem tilt_conv {p q : T → ℝ} {L : CV → ℂ} {h : CV}
    (hp : ∀ i, (q i:ℂ) = tilted 1 (p i) (vec i) L h) (n : ℕ) (b : T) :
    (conv q n b : ℂ) = tilted n (conv p n b) (vec b) L h := by
  induction n generalizing b with
  | zero =>
    by_cases hb : b = 0
    · subst b; simp [conv,tilted,pair,vec]
    simp [conv,hb,tilted]
  | succ n ih =>
    rw [conv,conv,tilted,Complex.ofReal_tsum,Complex.ofReal_tsum,← tsum_mul_right]
    apply tsum_congr
    intro i
    rw [Complex.ofReal_mul,hp,ih,tilted,tilted,Complex.ofReal_mul]
    rw [mul_mul_mul_comm,← Complex.exp_add]
    congr 2
    simp [vec,pair]
    ring

variable {m M : ℝ} {p : T → ℝ} {μ : V}

private lemma Centered.inv_step (H : Centered p (disp μ) m M) (n : ℕ) (b : T) (k : V) :
    HasSum (fun i => p i * integrand (char p (disp μ)) n (shiftArg μ n (b-i)) k)
      (integrand (char p (disp μ)) (n+1) (shiftArg μ (n+1) b) k) := by
  let z := char p (disp μ) k
  let x := dot k (shiftArg μ (n+1) b)
  have h := ((H.char_sum k).mul_left (z^n)).mul_right (phase x)
  unfold integrand
  rw [pow_succ]
  refine (Complex.hasSum_re h).congr_fun fun i => ?_
  have eq : dot k (shiftArg μ n (b-i)) = dot k (disp μ i) + x := by
    simp [x,dot,disp,shiftArg,vec]; ring
  rw [eq,phase_add]
  symm
  change (z^n * ((p i:ℂ) * _) * _).re = p i * (z^n * _).re
  rw [show z^n * ((p i:ℂ) * phase (dot k (disp μ i))) * phase x =
    (p i:ℂ) * (z^n * (phase (dot k (disp μ i))*phase x)) by ring]
  simp

theorem Centered.inversion (H : Centered p (disp μ) m M) (n : ℕ) (b : T) :
    (∫ k in bz, integrand (char p (disp μ)) n (shiftArg μ n b) k) =
      (2*π)^2 * conv p n b := by
  induction n generalizing b with
  | zero =>
    have h : Integrable (fun k => chi k (-b)) (volume.restrict bz) :=
      .of_bound (chi_cont _).measurable.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun k => (norm_chi _ _).le)
    have eq (k : V) : integrand (char p (disp μ)) 0 (shiftArg μ 0 b) k =
        RCLike.re (chi k (-b)) := by
      change _ = (chi k (-b)).re
      simp [integrand,chi,shiftArg,vec,dot]
    simp_rw [eq]
    rw [integral_re h,chi_int,conv]
    by_cases hb : b = 0 <;> simp [hb,pow_two]
  | succ n ih =>
    let F := fun (i : T) (k : V) =>
      p i * integrand (char p (disp μ)) n (shiftArg μ n (b-i)) k
    have hm (i : T) : Continuous (F i) := by
      have h := H.cont
      unfold F integrand phase dot
      fun_prop
    have hi := hasSum_integral_of_dominated_convergence (μ := volume.restrict bz)
      (F := F) (f := integrand (char p (disp μ)) (n+1) (shiftArg μ (n+1) b))
      (fun i _ => p i) (fun i => (hm i).measurable.aestronglyMeasurable) (fun i =>
        Filter.Eventually.of_forall fun k => by
          have hz : ‖char p (disp μ) k‖ ≤ 1 := (H.char_sum k).norm_le_of_bounded H.total
            fun j => by simp [abs_of_nonneg (H.nonneg j)]
          rw [show F i k = _ from rfl,norm_mul,Real.norm_eq_abs,abs_of_nonneg (H.nonneg i)]
          apply mul_le_of_le_one_right (H.nonneg i)
          rw [integrand,Real.norm_eq_abs]
          apply (Complex.abs_re_le_norm _).trans
          rw [norm_mul,phase_norm,mul_one,norm_pow]
          exact pow_le_one₀ (norm_nonneg _) hz)
      (Filter.Eventually.of_forall fun _ => H.total.summable) (integrable_const _)
      (Filter.Eventually.of_forall (H.inv_step n b))
    rw [← hi.tsum_eq,conv,← tsum_mul_left]
    apply tsum_congr
    intro i
    unfold F
    rw [integral_const_mul,ih,mul_left_comm]

def prefactor (p : T → ℝ) (μ : V) :=
  (∫ k, leading (halfVar p (disp μ)) k) / (2*π)^2

def realError (m M : ℝ) := rawError (rate m) (taylorConst m M) / (2*π)^2

theorem Centered.real_local_limit (H : Centered p (disp μ) m M) {n : ℕ} (hn : 0 < n) (b : T) :
    |(n:ℝ) * conv p n b - prefactor p μ| ≤ realError m M / n * (1+‖shiftArg μ n b‖^2) := by
  have h := H.fourier.local_limit hn (shiftArg μ n b)
  rw [H.inversion] at h
  unfold prefactor realError
  have hpi : 0 < (2*π)^2 := by positivity
  rw [← mul_div_cancel_right₀ ((n:ℝ)*conv p n b) hpi.ne',← sub_div,abs_div,abs_of_pos hpi]
  rw [show (n:ℝ)*conv p n b*(2*π)^2 = (n:ℝ)*((2*π)^2*conv p n b) by ring]
  apply (div_le_div_of_nonneg_right h hpi.le).trans
  exact le_of_eq (by ring)

end Melting.Upper
