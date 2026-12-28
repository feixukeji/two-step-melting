import Melting.Monotone

/-! Gaussian exponential moments by positivity of the translated kernel. -/
noncomputable section
open MeasureTheory Real Orientation.Joint
open scoped RealInnerProductSpace
namespace Melting

variable {ι : Type} [Fintype ι]

lemma gaussian_psd {I : Type} [Fintype I] (z : I → EuclideanSpace ℝ ι) (x : I → ℝ) :
    0 ≤ ∑ i, ∑ j, exp (-‖z i-z j‖^2) * cos (x i-x j) := by
  have hh := (start (ι := I)).bonds (show (0:ℝ) < 2 by norm_num) Finset.univ
    (fun k i => z i k) 0
  have he (i j) : -(2:ℝ) * (∑ k, (z i k - z j k)^2) / 2 = -‖z i-z j‖^2 := by
    simp [EuclideanSpace.real_norm_sq_eq]; ring
  simpa only [waveSum,he,one_mul] using (hh x).1

lemma gaussian_difference {I : Type} [Fintype I] (z : I → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    0 ≤ ∑ i, ∑ j, (2*exp (-‖z i-z j‖^2) - exp (-‖z i-z j-v‖^2) -
      exp (-‖z i-z j+v‖^2)) := by
  let Y := fun i : I × Bool => if i.2 then z i.1 + v else z i.1
  let F := fun i : I × Bool => if i.2 then π else 0
  have ht := gaussian_psd Y F
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Y,F,Bool.false_eq_true,
    ↓reduceIte,sub_self,cos_zero,mul_one,sub_zero,zero_sub,cos_neg,cos_pi,
    sub_add_cancel,sub_add_eq_sub_sub,add_sub_right_comm,Finset.sum_add_distrib] at ht
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [← Finset.sum_mul] at ht
  linarith only [ht]

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] [NeZero μ] {Γ : AddSubgroup G}

theorem shift_gaussian (H : Window.Data μ Γ) (A : G →+ EuclideanSpace ℝ ι)
    (hm : Measurable A) (hg : ∀ m ∈ Γ, A m = 0)
    (hA : ∀ z, H.cost z = ‖A z‖^2) (v : EuclideanSpace ℝ ι) :
    (∫ z, exp (-‖A z-v‖^2) ∂μ) ≤ ∫ z, exp (-‖A z‖^2) ∂μ := by
  let w := fun (v : EuclideanSpace ℝ ι) (z : G) => exp (-‖A z-v‖^2)
  have hw (u) : Integrable (w u) μ := by
    have hi := Window.window_integrable H (by norm_num : (0:ℝ) < 1/2)
    refine (hi.const_mul (exp (‖u‖^2))).mono'
      (((hm.sub measurable_const).norm.pow_const _).neg.exp.aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖exp (-‖A z - u‖ ^ 2)‖ ≤ exp (‖u‖ ^ 2) * Window.window H (1/2) z
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),Window.window,hA,← exp_add,exp_le_exp]
    nlinarith only [sq_nonneg (‖A z‖-2*‖u‖),sq_le_sq.mpr
      (show |‖A z‖-‖u‖| ≤ |‖A z-u‖| from
        (abs_norm_sub_norm_le _ _).trans (le_abs_self _))]
  have hp : 0 ≤ ∫ z, 2*w 0 z - w v z - w (-v) z ∂μ := by
    apply Window.positive_integral H
    · have he (u) : Measurable (w u) := ((hm.sub measurable_const).norm.pow_const _).neg.exp
      exact ((measurable_const.mul (he _)).sub (he _)).sub (he _)
    · exact (((hw 0).const_mul 2).sub (hw _)).sub (hw _)
    · intro m h z; simp [w,hg m h]
    · intro z
      have he (u) : w u (-z) = w (-u) z := by simp only [w,map_neg,norm_neg,sub_neg_eq_add,show -A z-u= -(A z+u) by abel]
      rw [he,he,he,neg_zero,neg_neg]; ring
    · intro N z
      simpa only [w,map_sub,sub_zero,sub_neg_eq_add] using gaussian_difference
        (fun i => A (z i)) v
  have ht : Integrable (fun z => 2*w 0 z - w v z) μ := ((hw 0).const_mul 2).sub (hw _)
  rw [integral_sub ht (hw (-v)),integral_sub ((hw 0).const_mul 2) (hw v),integral_const_mul] at hp
  have he := H.law.inv (w v) (by intro m h z; simp [w,hg m h])
  have hn (z) : w v (-z) = w (-v) z := by simp only [w,map_neg,norm_neg,sub_neg_eq_add,show -A z-v= -(A z+v) by abel]
  simp_rw [hn] at he
  rw [he] at hp
  have hz : (∫ z, w v z ∂μ) ≤ ∫ z, w 0 z ∂μ := by linarith only [hp]
  simpa only [w,sub_zero] using hz

theorem exponential_moment (H : Window.Data μ Γ) (A : G →+ EuclideanSpace ℝ ι)
    (hm : Measurable A) (hg : ∀ m ∈ Γ, A m = 0)
    (hA : ∀ z, H.cost z = ‖A z‖^2) (v : EuclideanSpace ℝ ι) :
    (∫ z, exp (-H.cost z) * exp ⟪v,A z⟫ ∂μ) ≤
      exp (‖v‖^2/4) * ∫ z, exp (-H.cost z) ∂μ := by
  have h := shift_gaussian H A hm hg hA ((1/2:ℝ) • v)
  have eq (z) : exp (-H.cost z) * exp ⟪v,A z⟫ =
      exp (‖v‖^2/4) * exp (-‖A z - (1/2:ℝ) • v‖^2) := by
    rw [hA,← exp_add,← exp_add,norm_sub_sq_real,real_inner_smul_right,
      real_inner_comm,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    congr 1; ring
  simp_rw [eq,integral_const_mul,hA]
  exact mul_le_mul_of_nonneg_left h (exp_nonneg _)

end Melting
