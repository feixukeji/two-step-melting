import Melting.Window
import Melting.Gaussian
import Melting.FullRows

noncomputable section
open MeasureTheory Real Orientation
namespace Melting
set_option linter.unusedSectionVars false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] [NeZero μ] {Γ : AddSubgroup G}
  {Λ : Region} {ι : Type} [Fintype ι]

def mean (μ : Measure G) (q f : G → ℝ) :=
  (∫ x, gauss q x * cos (f x) ∂μ) / ∫ x, gauss q x ∂μ

lemma linear_bound (A : Plane Λ →ₗ[ℝ] EuclideanSpace ℝ ι)
    (ha : Function.Injective A) (F : Plane Λ →ₗ[ℝ] ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, F x ^ 2 ≤ M * ‖A x‖^2 := by
  obtain ⟨B,hb⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  let L := (F.comp B).toContinuousLinearMap
  refine ⟨‖L‖^2,sq_nonneg _,fun x => ?_⟩
  have he : L (A x) = F x := congrArg F (show B (A x) = x from LinearMap.congr_fun hb x)
  have h := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (A x)) 2
  rwa [he,Real.norm_eq_abs,sq_abs,mul_pow] at h

structure Encoding (Γ : AddSubgroup G) (Λ : Region) where
  val : G →+ Plane Λ
  vanishes : ∀ m ∈ Γ, val m = 0
  meas : ∀ F : Plane Λ →ₗ[ℝ] ℝ, Measurable (fun z => F (val z))

namespace Encoding
variable (Y : Encoding Γ Λ) (A : Plane Λ →ₗ[ℝ] EuclideanSpace ℝ ι)

def row (F : Plane Λ →ₗ[ℝ] ℝ) := F.toAddMonoidHom.comp Y.val

lemma character (F : Plane Λ →ₗ[ℝ] ℝ) : Character Γ (Y.row F) := by
  refine ⟨Y.meas F,fun m hm => ⟨0,?_⟩⟩
  change F (Y.val m) = _
  rw [Y.vanishes m hm,map_zero]; simp

def energyRows (i : ι) : G →+ ℝ := Y.row ((EuclideanSpace.proj i).toLinearMap.comp A)

lemma rows : Rows Γ (Y.energyRows A) := by
  constructor
  · intro i; exact Y.meas ((EuclideanSpace.proj i).toLinearMap.comp A)
  · intro i m hm
    change A (Y.val m) i = _
    rw [Y.vanishes m hm,map_zero]; rfl

def cost (x : G) := ‖A (Y.val x)‖^2

lemma cost_eq : squares Finset.univ (Y.energyRows A) = Y.cost A := by
  funext x
  rw [cost,EuclideanSpace.real_norm_sq_eq]; rfl

lemma law {t : ℝ} (hi : Integrable (gauss fun z => t * Y.cost A z) μ) :
    QuadraticLaw μ Γ (fun z => t * Y.cost A z) := by
  rw [← Y.cost_eq] at hi ⊢
  exact (Y.rows A).law _ _ hi

variable (F : Plane Λ →ₗ[ℝ] ℝ)

theorem monotone (h : CellLaw μ Γ) (s t : ℝ) (hst : s ≤ t)
    (hi : Integrable (gauss fun z => s * Y.cost A z) μ)
    (hj : Integrable (gauss fun z => t * Y.cost A z) μ) :
    mean μ (fun z => s * Y.cost A z) (Y.row F) ≤
    mean μ (fun z => t * Y.cost A z) (Y.row F) := by
  have hh := increase h (Y.character F) (Y.rows A) Finset.univ hst (by rwa [Y.cost_eq])
  rw [Y.cost_eq] at hh
  unfold mean
  rw [div_le_div_iff₀ (gauss_pos (Y.law A hi)) (gauss_pos (Y.law A hj)),mul_comm _ (∫ x, gauss _ x ∂μ)]
  unfold Improves wave at hh
  linarith only [hh]

theorem positive (h : CellLaw μ Γ) (ha : Function.Injective A)
    (hi : ∀ t : ℝ, 0 < t → Integrable (gauss fun z => t * Y.cost A z) μ)
    {t : ℝ} (ht : 0 < t) :
    0 < mean μ (fun z => t * Y.cost A z) (Y.row F) := by
  let H : Window.Data μ Γ := ⟨Y.cost A,fun x => sq_nonneg _,h,fun t ht => Y.law A (hi t ht)⟩
  let B := √t • A
  have hb : Function.Injective B := fun x y he => ha
    (smul_right_injective _ (show √t ≠ 0 by positivity) he)
  obtain ⟨M,hM,hm⟩ := linear_bound B hb F
  let q := fun z => t * Y.cost A z
  let K := exp (-(M/4))
  have he (z) : gauss q z = exp (-‖B (Y.val z)‖^2) := by
    simp [B,norm_smul,mul_pow,Real.sq_sqrt ht.le,gauss,q,cost]
  have hq := Y.law A (hi t ht)
  have hi' := (Y.character F).int_mul (hi t ht)
  have hk : 0 ≤ ∫ z, gauss q z * (cos (Y.row F z) - K) ∂μ := by
    apply Window.positive_integral H
    · exact hq.meas.neg.exp.mul (((Y.character F).meas.cos).sub measurable_const)
    · simp_rw [mul_sub]; exact hi'.sub ((hi t ht).mul_const K)
    · intro m hγ x
      simp only [he,row,AddMonoidHom.comp_apply,map_add,Y.vanishes m hγ,map_zero,zero_add]
    · intro z; simp [he,row]
    · intro n z
      simp only [he,show ∀ x, Y.row F x = F (Y.val x) from fun _ => rfl,map_sub]
      simpa! only [map_sub,K]  using gaussian_test B F hM hm (fun i => Y.val (z i))
  simp_rw [mul_sub] at hk
  have hx : Integrable (fun z => gauss q z * cos (Y.row F z)) μ := hi'
  rw [integral_sub hx ((hi t ht).mul_const K),integral_mul_const] at hk
  have hp : 0 < ∫ z, gauss q z ∂μ := gauss_pos hq
  exact div_pos (lt_of_lt_of_le (mul_pos hp (exp_pos _)) (sub_nonneg.mp hk)) hp

end Encoding
end Melting
