import Orientation.Joint.Average
import Orientation.Joint.Gaussian
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Orientation.Joint Real InnerProductSpace
open scoped RealInnerProductSpace
namespace Melting
variable {ι X : Type} [Fintype ι] [AddCommGroup X] [Module ℝ X]
  (A : X →ₗ[ℝ] EuclideanSpace ℝ ι) (F : X →ₗ[ℝ] ℝ) {M : ℝ}

lemma dual_row (hM : 0 ≤ M) (h : ∀ x, (F x)^2 ≤ M * ‖A x‖^2) :
    ∃ s : EuclideanSpace ℝ ι, ‖s‖^2 ≤ M ∧ ∀ x, F x = ⟪s,A x⟫ := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have ha (y : LinearMap.range A) : A (g y) = y := congrArg Subtype.val
    (show A.rangeRestrict (g y) = y from LinearMap.congr_fun hg y)
  let L := F.comp g
  have hb (y) : ‖L y‖ ≤ √M * ‖y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Real.norm_eq_abs,sq_abs,mul_pow,sq_sqrt hM]
    have hh := h (g y)
    rw [ha] at hh
    exact hh
  obtain ⟨φ,hφ,hn⟩ := exists_extension_norm_eq (LinearMap.range A) (L.mkContinuous _ hb)
  refine ⟨(toDual ℝ _).symm φ,?_,fun x => ?_⟩
  · rw [LinearIsometryEquiv.norm_map,hn]
    exact (pow_le_pow_left₀ (norm_nonneg (L.mkContinuous _ hb)) (L.mkContinuous_norm_le
      (sqrt_nonneg _) hb) 2).trans_eq (sq_sqrt hM)
  · rw [toDual_symm_apply]
    let y := A.rangeRestrict x
    have he : F x = F (g y) := by
      have ht := h (x - g y)
      rw [map_sub,map_sub,ha,show (y : EuclideanSpace ℝ ι) = A x from rfl,
        sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))
    exact he.trans (hφ y).symm

theorem gaussian_test (hM : 0 ≤ M) (h : ∀ x, (F x)^2 ≤ M * ‖A x‖^2)
    {I : Type} [Fintype I] (z : I → X) :
    0 ≤ ∑ i, ∑ j, exp (-‖A (z i - z j)‖^2) *
      (cos (F (z i - z j)) - exp (-(M/4))) := by
  obtain ⟨s,hs,he⟩ := dual_row A F hM h
  have hc : Compare (fun i j => exp (-‖A (z i - z j)‖^2)) (fun i => F (z i)) (M/4) := by
    have hh := (start (ι := I)).bonds (show (0:ℝ) < 2 by norm_num) Finset.univ
      (fun k i => A (z i) k) (fun k => s k)
    have hd : Compare (fun i j => exp (-‖A (z i - z j)‖^2)) (fun i => F (z i)) (‖s‖^2/4) := by
      convert hh using 1
      · funext i j
        simp [map_sub,EuclideanSpace.real_norm_sq_eq]
        ring_nf
      · funext i
        simp [he,PiLp.inner_apply,Finset.sum_apply,mul_comm]
      · rw [EuclideanSpace.real_norm_sq_eq]; norm_num
    exact hd.weaken (by linarith)
  simpa only [map_sub] using hc.test

end Melting
