import Melting.Fine.ShiftCost
import Melting.Fine.AiryWave
import Melting.Fine.Strain.Calculus

/-! Shift the curl in a prescribed direction h. An arbitrary transverse
bond rotation removes most of h in the diagonal comparison. -/
noncomputable section
open Orientation Real MeasureTheory Finset ProbabilityTheory
open Melting.Upper.Block
namespace Melting.Fine.Strain

variable {Λ : Region} {w β : ℝ} (H : Edge → ℝ) (h : Face → V)

def lifted (Λ : Region) : BondArray Λ := fun i => rot H i
def defect (Λ : Region) (f : Face) := h f - curlRow Λ f (lifted H Λ)
def defectSum (Λ : Region) := ∑ f ∈ faces Λ, Orientation.sq (defect H h Λ f)
def hSum (Λ : Region) := ∑ f ∈ faces Λ, Orientation.sq (h f)

lemma defect_nn (Λ : Region) : 0 ≤ defectSum H h Λ := sum_nonneg fun _ _ => sq_nonneg' _
lemma hSum_nn (Λ : Region) : 0 ≤ hSum h Λ := sum_nonneg fun _ _ => sq_nonneg' _

def adjusted (Λ : Region) (f : Face) : Aug Λ →ₗ[ℝ] V where
  toFun x := curlRow Λ f x.1 + x.2 • defect H h Λ f
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [smul_add,mul_smul]

def initial (Λ : Region) (w β : ℝ) : QuadraticForm ℝ (Aug Λ) :=
  (β/2) • (elasticSq Λ).comp (LinearMap.fst ℝ _ _) +
    (β*w) • ∑ f ∈ faces Λ, vSq.comp (adjusted H h Λ f)

def finalForm (Λ : Region) (w β : ℝ) : QuadraticForm ℝ (Aug Λ) :=
  rate w β • (∑ e : ↥(edges Λ), vSq.comp (coords.comp
    ((LinearMap.proj e).comp (LinearMap.fst ℝ _ _)))) +
  (2*β*w*defectSum H h Λ) •
    QuadraticMap.linMulLin (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)

lemma initial_eval (x : Aug Λ) :
    initial H h Λ w β x = β/2 * elasticSq Λ x.1 +
      β*w * ∑ f ∈ faces Λ, Orientation.sq (adjusted H h Λ f x) := by
  simp [initial,vSq_eval]

lemma final_eval (x : Aug Λ) :
    finalForm H h Λ w β x = rate w β * (∑ i, size (coords (x.1 i))) +
      2*β*w*defectSum H h Λ*x.2^2 := by
  simp [finalForm,vSq_eval,size,Orientation.sq,dot,pow_two]

lemma form_comparison (hw : 0 < w) (hb : 0 < β) (x : Aug Λ) :
    initial H h Λ w β x ≤ finalForm H h Λ w β x := by
  have h₁ : (∑ f ∈ faces Λ, Orientation.sq (adjusted H h Λ f x)) ≤
      2*curlSq Λ x.1 + 2*defectSum H h Λ * x.2^2 := by
    rw [curl_eval,defectSum,mul_sum,mul_sum,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro f _
    exact (sq_add_bound (curlRow Λ f x.1) (x.2 • defect H h Λ f)).trans_eq (by
      simp [curlRow,Orientation.sq,dot]; ring)
  have ht := Hot.curl_boundV (Λ := Λ) (X := extendB Λ x.1) (inactive x.1)
  have he : elasticSq Λ x.1 ≤ ∑ i ∈ edges Λ, Orientation.sq (extendB Λ x.1 i) := by
    rw [elastic_eval]
    apply sum_le_sum
    intro i _
    exact (sq_dot_le _ _).trans_eq (by rw [dir_sq,one_mul])
  have hd : (∑ i ∈ edges Λ, Orientation.sq (extendB Λ x.1 i)) ≤
      2 * ∑ i, size (coords (x.1 i)) := by
    rw [← sum_attach (edges Λ),mul_sum,univ_eq_attach]
    exact sum_le_sum fun i _ => by simpa [extendB_apply,i.property] using coord_cost (x.1 i)
  rw [← curl_eval] at ht
  rw [initial_eval,final_eval,rate]
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hb hw).le,
    mul_le_mul_of_nonneg_left he hb.le,mul_le_mul_of_nonneg_left ht (mul_pos hb hw).le,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ β * (1+24*w) by positivity)]

def addRot (Λ : Region) (s : ℝ) : Aug Λ := (s • lifted H Λ,s)
def probe (Λ : Region) (w β : ℝ) (p : Sample Λ) :=
  2*β*w*faceTest (faces Λ) h (state Λ p)

lemma initial_weight (hw : 0 < w) (s : ℝ) (p : Sample Λ) :
    wt (inject Λ) (initial H h Λ w β) (addRot H Λ s) p =
      exp (-(β*w*hSum h Λ)*s^2) * (law Λ w β p * exp (s*probe h Λ w β p)) := by
  let X := inject Λ p + addRot H Λ s
  have hc (f) : adjusted H h Λ f X = -lat (q (state Λ p) f) + s • h f := by
    change curlRow Λ f (bondsAt Λ p+s • lifted H Λ) + ((0:ℝ)+s) • _ = _
    rw [map_add,map_smul,zero_add,defect,smul_sub,add_assoc,add_sub_cancel]
    simp [curlRow,extendB_bonds,sampleB,state,curl_B]
  have he (e) (he : e ∈ edges Λ) : P (extendB Λ X.1) e = P (sampleB p) e := by
    change P (extendB Λ (bondsAt Λ p + s • lifted H Λ)) e = _
    rw [map_add,map_smul,extendB_bonds,P]
    simp [extendB_apply,he,lifted,rot,P,dot,J]; ring
  have he' : elasticSq Λ X.1 = ∑ i ∈ edges Λ, (P (sampleB p) i)^2 := by
    rw [elastic_eval]
    exact sum_congr rfl fun _ hi => congrArg (fun a => a^2) (he _ hi)
  have hs (f) : Orientation.sq (adjusted H h Λ f X) =
      Orientation.sq (curl (sampleB p) f) + s^2*Orientation.sq (h f) -
        2*s*dot (h f) (lat (q (state Λ p) f)) := by
    rw [hc]; simp [sampleB,state,curl_B,Orientation.sq,dot]; ring
  change exp (-initial H h Λ w β X) = _
  rw [initial_eval,he',law,density_eq hw,← exp_add,← exp_add]
  simp only [hs,zero_mul,add_zero,sum_sub_distrib,sum_add_distrib,← mul_sum,probe,faceTest,hSum]
  congr 1; ring

lemma tilted_int (hw : 0 < w) (hb : 0 < β) (Λ : Region) (s : ℝ) :
    Integrable (fun p => law Λ w β p * exp (s*probe h Λ w β p)) (reference Λ) := by
  have hm : Measurable (probe h Λ w β) :=
    measurable_const.mul (Controlled.face _ _).meas
  have hi := integrable_density Λ 0 0 0 (admissible_quadratic hw) (half_pos hb)
  let C := exp (2*β*w*hSum h Λ*s^2)
  refine (hi.const_mul C).mono'
    (((measurable_density _ _ _ _ _ _).mul (measurable_const.mul hm).exp).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  have hf (f : Face) : 2*s*dot (h f) (lat (q (state Λ p) f)) ≤
      2*s^2*Orientation.sq (h f) + Orientation.sq (curl (sampleB p) f)/2 := by
    have hh := sq_nonneg' (2*s • h f - lat (q (state Λ p) f))
    simp [Orientation.sq,dot,sampleB,curl_B,state] at *
    linarith only [hh]
  have ht := sum_le_sum (s := faces Λ) (fun i _ => hf i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_div] at ht
  simp only [C,law,density_eq hw,← exp_add,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    exp_le_exp,zero_mul,add_zero,hSum,probe,faceTest]
  linarith only [mul_le_mul_of_nonneg_left ht (mul_pos hb hw).le,
    mul_nonneg hb.le (sum_nonneg (s := edges Λ) (fun e _ => sq_nonneg (P (sampleB p) e)))]

lemma init_int (hw : 0 < w) (hb : 0 < β) (Λ : Region) (s : ℝ) :
    Integrable (wt (inject Λ) (initial H h Λ w β) (addRot H Λ s)) (reference Λ) := by
  simp_rw [show wt (inject Λ) (initial H h Λ w β) (addRot H Λ s) = _ from
    funext (initial_weight H h hw s)]
  exact (tilted_int h hw hb _ _).const_mul _

def diagonalZ (Λ : Region) (w β s : ℝ) :=
  part (reference Λ) (inject Λ) (finalForm H h Λ w β) (addRot H Λ s)

lemma diag_int (hw : 0 < w) (hb : 0 < β) (Λ : Region) (s : ℝ) :
    Integrable (wt (inject Λ) (finalForm H h Λ w β) (addRot H Λ s)) (reference Λ) :=
  wt_mono (inject_meas Λ) (form_comparison H h hw hb) (init_int H h hw hb Λ s)

theorem diagonal_eval (hw : 0 < w) (hb : 0 < β) (hu : rate w β ≤ eps/4)
    (Λ : Region) (s : ℝ) :
    diagonalZ H h Λ w β s = exp (-(2*β*w*defectSum H h Λ)*s^2) *
      (level (rate w β) ^ (edges Λ).card * total Λ (rate w β) (s • liftRot H)) := by
  have hr := rate_pos hw hb
  have he (z : Disp Λ) (m : Slip Λ) :
      wt (inject Λ) (finalForm H h Λ w β) (addRot H Λ s) (m,z) =
      exp (-(2*β*w*defectSum H h Λ)*s^2) * ∏ i : ↥(edges Λ),
        atom (rate w β) (Upper.link z i + (s • liftRot H) i) (m i) := by
    have hi (i : ↥(edges Λ)) : coords ((inject Λ (m,z)+addRot H Λ s).1 i) =
        Upper.link z i + (s • liftRot H) i - cast (m i) := by
      change coords (bondsAt Λ (m,z) i + s • rot H i) = _
      rw [map_add,map_smul,sample_coords,Pi.smul_apply,liftRot]; abel
    rw [wt,final_eval,show (inject Λ (m,z)+addRot H Λ s).2 = s from zero_add _]
    simp_rw [hi]
    rw [neg_add,add_comm,exp_add,← neg_mul,← neg_mul (rate w β),mul_sum,exp_sum]
    rfl
  rw [diagonalZ,part,reference,integral_prod_symm _ (diag_int H h hw hb Λ s)]
  simp_rw [he,integral_const_mul,slip_average hr,integral_const_mul]
  rw [integral_finsetSum _ (fun _ _ => term_int hr hu _ _)]
  rfl

end Melting.Fine.Strain
