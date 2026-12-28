import Melting.Fine.Strain.Compare
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Change of Gaussian precision by a square. We write the covariance
using the polar map of the entire cost (including the factor 1/2). -/
noncomputable section
open Real MeasureTheory Finset QuadraticMap
namespace Melting.Fine.Scalar

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {P Q : QuadraticForm ℝ X}

lemma nonsingular (hp : P.PosDef) : Function.Bijective P.polarBilin := by
  have hi : Function.Injective P.polarBilin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hh := LinearMap.congr_fun hx x
    rw [polarBilin_apply_apply,polar_self,LinearMap.zero_apply,two_smul] at hh
    exact hp.le_zero_iff.mp (by linarith)
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [Module.finrank_linearMap_self]

def inverse (hp : P.PosDef) := (LinearEquiv.ofBijective P.polarBilin (nonsingular hp)).symm
def variance (hp : P.PosDef) (F : X →ₗ[ℝ] ℝ) := F (inverse hp F)

lemma inverse_eq (hp : P.PosDef) (F : X →ₗ[ℝ] ℝ) (x : X) :
    P.polarBilin (inverse hp F) x = F x :=
  LinearMap.congr_fun ((LinearEquiv.ofBijective P.polarBilin
    (nonsingular hp)).apply_symm_apply F) x

lemma inverse_unique (hp : P.PosDef) (F : X →ₗ[ℝ] ℝ) (x : X)
    (h : ∀ y, P.polarBilin x y = F y) : inverse hp F = x :=
  (nonsingular hp).1 (LinearMap.ext fun y => (inverse_eq hp F y).trans (h y).symm)

lemma variance_eq (hp : P.PosDef) (F : X →ₗ[ℝ] ℝ) : variance hp F = 2*P (inverse hp F) := by
  rw [variance,← inverse_eq hp F (inverse hp F),polarBilin_apply_apply,polar_self,two_smul,two_mul]

lemma variance_nn (hp : P.PosDef) (F : X →ₗ[ℝ] ℝ) : 0 ≤ variance hp F :=
  (variance_eq hp F).ge.trans' (mul_nonneg (by norm_num) (hp.nonneg _))

lemma inverse_symm (hp : P.PosDef) (F L : X →ₗ[ℝ] ℝ) :
    L (inverse hp F) = F (inverse hp L) := by
  rw [← inverse_eq hp L (inverse hp F),← inverse_eq hp F (inverse hp L),
    polarBilin_apply_apply,polar_comm]
  rfl

omit [FiniteDimensional ℝ X] in
lemma square_polar {L : X →ₗ[ℝ] ℝ} (he : ∀ x, Q x = P x + L x ^ 2) (x y : X) :
    Q.polarBilin x y = P.polarBilin x y + 2*L x*L y := by
  simp only [polarBilin_apply_apply,polar,he,map_add]
  ring

lemma change_variance (hp : P.PosDef) (hq : Q.PosDef) {L : X →ₗ[ℝ] ℝ}
    (he : ∀ x, Q x = P x + L x ^ 2) (F : X →ₗ[ℝ] ℝ) :
    variance hp F - variance hq F = 2 * F (inverse hp L)^2 / (1 + 2*variance hp L) := by
  let d := 1 + 2*variance hp L
  have hd : 0 < d := by unfold d; linarith [variance_nn hp L]
  have ht : inverse hq F = inverse hp F - (2*F (inverse hp L)/d) • inverse hp L := by
    apply inverse_unique
    intro y
    rw [square_polar he,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      inverse_eq,inverse_eq,smul_eq_mul,map_sub,map_smul,smul_eq_mul,inverse_symm hp F L,
      ← show variance hp L = L (inverse hp L) from rfl]
    field_simp
    unfold d; ring
  rw [variance,variance,ht,map_sub,map_smul,smul_eq_mul]
  unfold d; ring

lemma complete (hp : P.PosDef) {L : X →ₗ[ℝ] ℝ}
    (he : ∀ x, Q x = P x + L x ^ 2) (x : X) (t : ℝ) :
    (1+2*variance hp L)/4*t^2 + Q (x+t • inverse hp L) =
    P x + ((1+2*variance hp L)/2)^2 * (t + 2*L x / (1+2*variance hp L))^2 := by
  have hd : 0 < 1+2*variance hp L := by linarith [variance_nn hp L]
  have hh := inverse_eq hp L x
  rw [polarBilin_apply_apply] at hh
  have h' := P.polar_smul_left t (inverse hp L) x
  rw [hh,smul_eq_mul,polar,add_comm (t • _),P.map_smul,smul_eq_mul] at h'
  rw [he,map_add L,map_smul L,smul_eq_mul,← show variance hp L = L (inverse hp L) from rfl]
  rw [show P (x+t • inverse hp L) = t*L x + t^2*(variance hp L/2) + P x by
    rw [variance_eq]; linarith only [h']]
  field_simp
  ring

lemma squares_repr (P Q : QuadraticForm ℝ X) (hle : ∀ x, P x ≤ Q x) :
    ∃ L : Fin (Module.finrank ℝ X) → X →ₗ[ℝ] ℝ,
      Q = P + ∑ i, QuadraticMap.linMulLin (L i) (L i) := by
  classical
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let D := Q-P
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm ℝ D)
  let e := D.isometryEquivWeightedSumSquares b hb
  let L := fun i => √(D (b i)) • ((LinearMap.proj i).comp e.toLinearEquiv.toLinearMap)
  refine ⟨L,?_⟩
  ext x
  rw [_root_.add_apply,← sub_eq_iff_eq_add',show Q x - P x = D x from rfl,
    ← e.map_app x,QuadraticMap.weightedSumSquares_apply,_root_.sum_apply]
  apply sum_congr rfl
  intro i _
  change D (b i) * (e x i * e x i) = (√(D (b i)) * e x i) * (√(D (b i)) * e x i)
  rw [← pow_two (√(D (b i)) * e x i),mul_pow,
    sq_sqrt (show 0 ≤ D (b i) from sub_nonneg.mpr (hle _)),pow_two]

end Melting.Fine.Scalar
