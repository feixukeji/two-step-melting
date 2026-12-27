import Melting.Upper.LocalLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! A uniform quadratic remainder for the centered complex log-MGF.
The logarithm is taken *after* centering, avoiding the branch cut caused
by an arbitrarily large translation of the distribution. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

def mgfTerm (p : T → ℝ) (w : CV) (i : T) :=
  (p i : ℂ) * Complex.exp (pair w (disp (bary p) i))
def mgf (p : T → ℝ) (w : CV) := ∑' i, mgfTerm p w i

variable {p : T → ℝ} {z : T} {m D : ℝ} {w : CV}

lemma Envelope.norm_disp (H : Envelope p z m D) (i : T) :
    ‖disp (bary p) (i+z)‖ ≤ taxicab i + massBound D := by
  rw [disp,vec_add,show vec i + vec z - bary p = vec i - (bary p-vec z) by abel]
  exact (norm_sub_le _ _).trans (add_le_add (vec_le i) H.bary_sum.2)

lemma Envelope.pair_mean (H : Envelope p z m D) (w : CV) :
    HasSum (fun i => (p i:ℂ)*pair w (disp (bary p) i)) 0 := by
  have h₁ := Complex.hasSum_ofReal.mpr (H.centered.mean (1,0))
  have h₂ := Complex.hasSum_ofReal.mpr (H.centered.mean (0,1))
  have h := (h₁.mul_left w.1).add (h₂.mul_left w.2)
  simp only [Complex.ofReal_zero,mul_zero,add_zero] at h
  refine h.congr_fun fun i => ?_
  simp [dot,pair]
  ring

lemma Envelope.kernel (H : Envelope p z m D) (hw : ‖w‖ ≤ 1) (i : T) :
    ‖pair w (disp (bary p) (i+z))‖ ≤ 2*(taxicab i + massBound D) := by
  apply (pair_bound _ _).trans
  have h := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_one] at h
  exact mul_le_mul h (H.norm_disp _) (norm_nonneg _) (by norm_num)

lemma Envelope.mgf_quad (H : Envelope p z m D) (hw : ‖w‖ ≤ 1) :
    ‖mgf p w - 1‖ ≤ momentBound D * ‖w‖^2 := by
  let f := fun i => mgfTerm p w i - ((p i:ℂ) + p i * pair w (disp (bary p) i))
  let B := D + 8*massBound D
  have hb (i : T) : ‖f (i+z)‖ ≤ exp (B-taxicab i)*‖w‖^2 := by
    let u := pair w (disp (bary p) (i+z))
    let t := taxicab i + massBound D
    have ht : 0 ≤ t := add_nonneg (taxi_pos _) (massBound_pos _).le
    have he : ‖Complex.exp u - (1+u)‖ ≤ ‖u‖^2*exp ‖u‖ := by
      simpa [Finset.sum_range_succ] using Complex.norm_exp_sub_sum_le_norm_mul_exp u 2
    have hu : ‖u‖ ≤ ‖w‖ * exp (2*t) := by
      apply (pair_bound _ _).trans
      rw [mul_comm 2,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [H.norm_disp i,add_one_le_exp (2*t)])
        (norm_nonneg _)
    have h1 : ‖u‖ ≤ 2*t := H.kernel hw i
    rw [show f (i+z) = (p (i+z):ℂ) * (Complex.exp u - (1+u)) by
      unfold f mgfTerm u; ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (H.nonneg _)]
    apply (mul_le_mul (H.upper i) (he.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2)
      (exp_le_exp.mpr h1) (exp_nonneg _) (by positivity))) (norm_nonneg _) (exp_nonneg _)).trans
    rw [mul_pow,← exp_nat_mul, mul_assoc (‖w‖^2),← exp_add,mul_left_comm,mul_comm (‖w‖^2),← exp_add]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply exp_le_exp.mpr
    unfold B t
    push_cast
    linarith only [taxi_pos i,massBound_pos D]
  have hs := (massBound_sum B).mul_right (‖w‖^2)
  have hf : Summable (f ∘ Equiv.addRight z) := hs.summable.of_norm_bounded hb
  have h := ((Equiv.addRight z).summable_iff.mp hf).hasSum
  have hlin := (Complex.hasSum_ofReal.mpr H.total).add (H.pair_mean w)
  have ht : HasSum (mgfTerm p w) ((∑' i, f i) + 1) := by
    simpa [f] using h.add hlin
  rw [mgf,ht.tsum_eq,add_sub_cancel_right]
  exact ((Equiv.addRight z).hasSum_iff.mpr h).norm_le_of_bounded hs hb

def localEll (κ : ℝ) (g : V) (h : CV) :=
  (ell κ g:ℂ) + pair (h-liftR g) (mean κ g) + Complex.log (mgf (law κ g) (h-liftR g))

variable {κ K : ℝ}

lemma localEll_real (hk : 1 ≤ κ) (g x : V) :
    localEll κ g (liftR x) = (ell κ x:ℂ) := by
  let r := ell κ x - ell κ g - dot (x-g) (mean κ g)
  have h (i : T) : mgfTerm (law κ g) (liftR x-liftR g) i =
      ((law κ x i * exp r : ℝ) : ℂ) := by
    rw [mgfTerm,exp_tilt hk g i,exp_tilt hk x i]
    change _ * Complex.exp (pair _ (vec i-mean κ g)) = _
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
      Complex.ofReal_exp,Complex.ofReal_exp,Complex.ofReal_exp,
      mul_assoc,mul_assoc,← Complex.exp_add,← Complex.exp_add]
    congr 2
    simp [r,dot,pair,liftR]
    ring
  have hm : mgf (law κ g) (liftR x-liftR g) = (exp r:ℂ) := by
    rw [mgf]
    simp_rw [h]
    rw [← Complex.ofReal_tsum,tsum_mul_right,(law_envelope hk le_rfl x).total.tsum_eq,one_mul]
  rw [localEll,hm,← Complex.ofReal_log (exp_pos _).le,log_exp]
  simp [r,dot,pair,liftR]

lemma remLog_quad (hk : 1 ≤ κ) (hu : κ ≤ K) (g : V) {h : CV} (n : ℕ)
    (hd : ‖h-liftR g‖ ≤ 1) (hs : momentBound (tailConst K)*‖h-liftR g‖^2 ≤ 1/2) :
    ‖remLog n (localEll κ g) ((n:ℝ) • mean κ g) (liftR g) h‖ ≤
      (n:ℝ) * (2 * momentBound (tailConst K)*‖h-liftR g‖^2) := by
  have hb := (law_envelope hk hu g).mgf_quad hd
  have hl := Complex.norm_log_one_add_half_le_self (hb.trans hs)
  rw [add_sub_cancel] at hl
  rw [remLog,localEll_real hk]
  rw [show localEll κ g h - (ell κ g:ℂ) =
    pair (h-liftR g) (mean κ g) + Complex.log (mgf (law κ g) (h-liftR g)) by
      unfold localEll; ring]
  rw [show pair (h-liftR g) ((n:ℝ) • mean κ g) =
    ((n:ℝ):ℂ) * pair (h-liftR g) (mean κ g) by simp [pair]; ring,
    mul_add,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [norm_nonneg (mgf (law κ g) (h-liftR g) - 1)]

end Melting.Upper
