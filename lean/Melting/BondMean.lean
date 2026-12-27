import Melting.BondLaw

noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Hot

variable {Λ : Region} {x y : T} {r a : ℝ} {k : V}

def sq3 (u : Offset) := u.1.1^2 + u.1.2^2 + u.2^2
def dot3 (u w : Offset) := u.1.1*w.1.1 + u.1.2*w.1.2 + u.2*w.2
def total3 (u : Bonds Λ) := ∑ i, sq3 (u i)
def test (F : Edge → Offset) (x y : T) (k : V) (a : ℝ) (z : Ensemble Λ) :=
  2*π*((∑ i : ↥(edges Λ), dot3 (F i) (Y Λ z i)) + insertion x y k a z.2)
def independent (r : ℝ) (z : Ensemble Λ) := π*r*total3 (Y Λ z)

lemma direct_sum (hr : 0 < r) (F t : ℝ) : Summable (direct r F t) := by
  have hs : Summable fun n : ℤ => exp (-‖n‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [Int.norm_eq_abs] using Real.summable_exp_neg_nat
  let b := π*r
  have hb : 0 < b := mul_pos pi_pos hr
  apply Summable.of_norm_bounded (hs.mul_left (exp (|t|+1/(4*b))))
  intro n
  simp only [direct,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),← exp_add,exp_le_exp,Int.norm_eq_abs]
  have hh : |(n:ℝ)| ≤ |(n:ℝ)+t| + |t| := by simpa using abs_sub ((n:ℝ)+t) t
  have he : |(n:ℝ)+t| - b*((n:ℝ)+t)^2 ≤ 1/(4*b) := by
    rw [le_div_iff₀ (by positivity)]
    have h := sq_nonneg (2*b*|(n:ℝ)+t|-1)
    nlinarith only [h,congrArg (fun x => b^2 * x) (sq_abs ((n:ℝ)+t))]
  unfold b at *
  linarith

def triple (r : ℝ) (F X : Offset) (l : Label) :=
  direct r F.1.1 X.1.1 l.1.1 * direct r F.1.2 X.1.2 l.1.2 * direct r F.2 X.2 l.2

set_option maxHeartbeats 500000 in
lemma triple_sum (hr : 0 < r) (F X : Offset) :
    Summable (triple r F X) ∧ (∑' l, triple r F X l) = thetaBond r F X := by
  have h₁ := (direct_sum hr F.1.1 X.1.1).norm
  have h₂ := (direct_sum hr F.1.2 X.1.2).norm
  have h₃ := (direct_sum hr F.2 X.2).norm
  have h := (summable_mul_of_summable_norm h₁ h₂).norm
  constructor
  · unfold triple
    exact (summable_mul_of_summable_norm h h₃).congr (fun _ => rfl)
  rw [thetaBond,tsum_mul_tsum_of_summable_norm h₁ h₂,tsum_mul_tsum_of_summable_norm h h₃]; rfl

lemma triple_eq (r : ℝ) (F X : Offset) (l : Label) :
    triple r F X l =
    (exp (-π*r * sq3 (castLabel l + X)) : ℂ) * unitPhase (dot3 F (castLabel l + X)) := by
  simp only [triple,direct,castLabel,sq3,dot3,Prod.fst_add,Prod.snd_add,phase_add,
    mul_add (-π*r),exp_add,Complex.ofReal_mul]
  ring

lemma wave_sum (hr : 0 < r) (F : Edge → Offset) (x y : T) (k : V) (a : ℝ) (z : Sites Λ) :
    (∑' n : Modes Λ, (gauss (independent r) (n,z) : ℂ) *
      Complex.exp ((test F x y k a (n,z) : ℂ) * Complex.I)) = freeBond Λ r F x y k a z := by
  let f := fun i : ↥(edges Λ) => triple r (F i) (siteLink z i)
  have hh := product_series f (fun i => (triple_sum hr (F i) (siteLink z i)).1)
  have he (i : ↥(edges Λ)) : thetaBond r (F i.val) (siteLink z i.val) = ∑' l, f i l :=
    (triple_sum hr _ _).2.symm
  unfold freeBond
  simp_rw [he]
  rw [← hh.2,← tsum_mul_left]
  apply tsum_congr
  intro n
  change (exp (-(π*r*total3 (Y Λ (n,z)))) : ℂ) *
    unitPhase ((∑ i : ↥(edges Λ), dot3 (F i) (Y Λ (n,z) i)) + insertion x y k a z) = _
  have ht (i : ↥(edges Λ)) : f i (n i) =
      (exp (-π*r * sq3 (Y Λ (n,z) i)) : ℂ) * unitPhase (dot3 (F i) (Y Λ (n,z) i)) :=
    triple_eq r _ _ _
  simp_rw [ht]
  rw [Finset.prod_mul_distrib,multi_phase,phase_add,← Complex.ofReal_prod,← exp_sum,
    ← Finset.mul_sum,total3,← neg_mul,← neg_mul]
  ring

lemma integral_wave (hr : 0 < r) (F : Edge → Offset) (x y : T) (k : V) (a : ℝ)
    (hi : Integrable (gauss (independent r)) (vol Λ)) :
    (∫ u : Ensemble Λ, (gauss (independent r) u : ℂ) *
      Complex.exp ((test F x y k a u : ℂ) * Complex.I) ∂vol Λ) =
      freeIntegral Λ r F x y k a := by
  let f := fun u : Ensemble Λ => (gauss (independent r) u : ℂ) *
      Complex.exp ((test F x y k a u : ℂ) * Complex.I)
  have ht : Continuous (fun u : Ensemble Λ => test F x y k a u) := by
    have hy := continuous_Y Λ
    have he (i : T) : Continuous (fun u : Ensemble Λ => zeroExtend u.2 i) := by
      unfold zeroExtend; split <;> fun_prop
    unfold test insertion dot3 dot pointV pointZ gamma
    fun_prop
  have hm : Integrable f (vol Λ) := by
    apply hi.norm.mono'
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable).mul
        (show Continuous (fun u : Ensemble Λ =>
          Complex.exp ((test F x y k a u : ℂ) * Complex.I)) by fun_prop).aestronglyMeasurable
    filter_upwards with u
    simp [f,Complex.norm_exp]
  rw [vol,integral_prod_symm _ hm,freeIntegral]
  apply integral_congr_ae
  filter_upwards [hm.prod_left_ae] with z hz
  rw [← wave_sum hr]
  exact count_tsum (integrable_count_iff.mp hz).of_norm

end Melting.Hot
