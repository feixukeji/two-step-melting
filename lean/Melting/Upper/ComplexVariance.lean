import Melting.Upper.Inverse

/-! Complex continuation of the half variance. d is the change of mean,
w is the change of tilt. The expression is analytic also with d,w
regarded as independent variables. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

def varTerm (p : T → ℝ) (d w : CV) (k : V) (i : T) :=
  mgfTerm p w i * (((dot k (disp (bary p) i) : ℝ):ℂ) - pair d k)^2 / 2
def varNum (p : T → ℝ) (d w : CV) (k : V) := ∑' i, varTerm p d w k i
def varC (p : T → ℝ) (d w : CV) (k : V) := varNum p d w k / mgf p w
def varCost (D : ℝ) := 8*momentBound D + 2*(momentBound D)^2

variable {p : T → ℝ} {z : T} {m D : ℝ} {d w : CV}

private lemma square_diff {a b u : ℂ} {t x y r : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hr : 0 ≤ r)
    (ha : ‖a‖ ≤ 2*r*t) (hb : ‖b‖ ≤ 2*r*y) (hy' : y ≤ 1)
    (hu : ‖u-1‖ ≤ x * exp (4*t)) :
    ‖u*(a-b)^2 - a^2‖ ≤ exp (8*t) * (8*(x+y)*r^2) := by
  have h1 : ‖a-b‖ ≤ 2*r*exp t := by
    apply (norm_sub_le _ _).trans
    apply (add_le_add ha hb).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp t]) (by positivity)
  have ha' : ‖a‖ ≤ 2*r*exp t :=
    ha.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp t]) (by positivity))
  have h2 : ‖a-b+a‖ ≤ 4*r*exp t := by linarith only [norm_add_le (a-b) a,h1,ha']
  rw [show u*(a-b)^2-a^2 = (u-1)*(a-b)^2-b*(a-b+a) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,norm_pow]
  apply (add_le_add (mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity)
    (by positivity)) (mul_le_mul hb h2 (norm_nonneg _) (by positivity))).trans
  have he : exp (4*t)*exp t^2 ≤ exp (8*t) := by
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast; linarith
  have he' : exp t ≤ exp (8*t) := exp_monotone (by linarith)
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ x*r^2 by positivity),
    mul_le_mul_of_nonneg_right he' (show 0 ≤ y*r^2 by positivity),
    show 0 ≤ exp (8*t)*x*r^2 by positivity]

lemma Envelope.var_diff (H : Envelope p z m D) (hd : ‖d‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (k : V) (i : T) :
    ‖varTerm p d w k (i+z) - varTerm p 0 0 k (i+z)‖ ≤
      exp (D+8*massBound D-taxicab i) * (4*(‖w‖+‖d‖)*‖k‖^2) := by
  let X := disp (bary p) (i+z)
  let t := taxicab i + massBound D
  have ht := add_nonneg (taxi_pos i) (massBound_pos D).le
  have hx : ‖X‖ ≤ t := H.norm_disp i
  have hu : ‖Complex.exp (pair w X) - 1‖ ≤ ‖w‖ * exp (4*t) := by
    have hh : ‖Complex.exp (pair w X)-1‖ ≤ ‖pair w X‖ * exp ‖pair w X‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (pair w X) 1
    have hb : ‖pair w X‖ ≤ ‖w‖ * exp (2*t) := by
      apply (pair_bound _ _).trans
      rw [mul_comm 2,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [hx,add_one_le_exp (2*t)]) (norm_nonneg _)
    apply (hh.trans (mul_le_mul hb (exp_monotone (H.kernel hw i))
      (exp_nonneg _) (by positivity))).trans
    rw [mul_assoc,← exp_add]
    exact le_of_eq (by unfold t; ring_nf)
  have ha : ‖(dot k X:ℂ)‖ ≤ 2*‖k‖*t := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (dot_abs k X).trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have hb : ‖pair d k‖ ≤ 2*‖k‖*‖d‖ := (pair_bound _ _).trans (le_of_eq (by ring))
  have h := square_diff ht (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ha hb hd hu
  rw [show varTerm p d w k (i+z) - varTerm p 0 0 k (i+z) =
      (p (i+z):ℂ) * (Complex.exp (pair w X)*((dot k X:ℂ) - pair d k)^2 - (dot k X:ℂ)^2)/2 by
        simp [varTerm,mgfTerm,X,pair]; ring,
    norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (H.nonneg _)]
  rw [Complex.norm_ofNat]
  apply (div_le_div_of_nonneg_right (mul_le_mul (H.upper i) h (norm_nonneg _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_assoc,← exp_add]
  have he : D - 10*taxicab i + 8*t ≤ D + 8*massBound D - taxicab i := by
    unfold t; linarith [taxi_pos i]
  linarith only [mul_le_mul_of_nonneg_right (exp_monotone he)
    (show 0 ≤ (‖w‖+‖d‖)*‖k‖^2 by positivity)]

lemma Envelope.var_zero (H : Envelope p z m D) (k : V) :
    HasSum (varTerm p 0 0 k) (halfVar p (disp (bary p)) k : ℂ) := by
  refine (Complex.hasSum_ofReal.mpr (H.centered.var_sum k).1).congr_fun fun i => ?_
  simp [varTerm,mgfTerm,pair]

lemma Envelope.var_sum (H : Envelope p z m D) (hd : ‖d‖ ≤ 1) (hw : ‖w‖ ≤ 1) (k : V) :
    HasSum (varTerm p d w k) (varNum p d w k) ∧
    ‖varNum p d w k - (halfVar p (disp (bary p)) k:ℂ)‖ ≤
      momentBound D * (4*(‖w‖+‖d‖)*‖k‖^2) := by
  let f := fun i => varTerm p d w k i - varTerm p 0 0 k i
  have hs := (massBound_sum (D+8*massBound D)).mul_right (4*(‖w‖+‖d‖)*‖k‖^2)
  have hf : Summable (f ∘ Equiv.addRight z) := hs.summable.of_norm_bounded (H.var_diff hd hw k)
  have ht : Summable (varTerm p d w k) := by
    simpa [f] using ((Equiv.addRight z).summable_iff.mp hf).add (H.var_zero k).summable
  exact ⟨ht.hasSum,((Equiv.addRight z).hasSum_iff.mpr
    (ht.hasSum.sub (H.var_zero k))).norm_le_of_bounded hs (H.var_diff hd hw k)⟩

lemma Envelope.mgf_lower (H : Envelope p z m D) (hw : ‖w‖ ≤ 1)
    (h : momentBound D * ‖w‖^2 ≤ 1/2) : 1/2 ≤ ‖mgf p w‖ := by
  have hb := (H.mgf_quad hw).trans h
  linarith [norm_sub_norm_le (1:ℂ) (mgf p w),norm_sub_rev (1:ℂ) (mgf p w),norm_one (α := ℂ)]

theorem Envelope.var_close (H : Envelope p z m D) (hd : ‖d‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : momentBound D * ‖w‖^2 ≤ 1/2) (k : V) :
    ‖varC p d w k - (halfVar p (disp (bary p)) k:ℂ)‖ ≤
      varCost D * (‖w‖+‖d‖) * ‖k‖^2 := by
  let G := mgf p w
  let Q := (halfVar p (disp (bary p)) k:ℂ)
  have hm : 1/2 ≤ ‖G‖ := H.mgf_lower hw h
  have hp : 0 < ‖G‖ := by linarith
  have hM : 0 < momentBound D := massBound_pos _
  have hq : ‖Q‖ ≤ momentBound D * ‖k‖^2 := by
    obtain ⟨_,hn,hu⟩ := H.centered.var_sum k
    simpa [Q,abs_of_nonneg hn] using hu
  have he : ‖G-1‖ ≤ momentBound D * (‖w‖+‖d‖) :=
    (H.mgf_quad hw).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg w,norm_nonneg d]) hM.le)
  change ‖varNum p d w k/G-Q‖ ≤ _
  rw [show varNum p d w k/G-Q = (varNum p d w k-Q - Q*(G-1))/G by
    have h0 := norm_pos_iff.mp hp
    field_simp; ring,norm_div,div_le_iff₀ hp]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply (add_le_add (H.var_sum hd hw k).2
    (mul_le_mul hq he (norm_nonneg _) (by positivity))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by unfold varCost; positivity))
  unfold varCost
  exact le_of_eq (by ring)

end Melting.Upper
