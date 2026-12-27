import Melting.AddSquares
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Comparison for arbitrary increases of a finite-dimensional quadratic form
on invariant linear data, including a positive semidefinite increment. -/
noncomputable section
open MeasureTheory Real
namespace Melting

variable {G X : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] [NeZero μ] {Γ : AddSubgroup G}
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

def Readable (Γ : AddSubgroup G) (T : G →+ X) :=
  (∀ m ∈ Γ, T m = 0) ∧ ∀ l : X →ₗ[ℝ] ℝ, Measurable (fun z => l (T z))

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem as_squares (T : G →+ X) (ht : Readable Γ T) (Q : QuadraticForm ℝ X)
    (hn : ∀ x, 0 ≤ Q x) :
    ∃ L : Fin (Module.finrank ℝ X) → G →+ ℝ, Rows Γ L ∧
      ∀ z, Q (T z) = squares Finset.univ L z := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨v,hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm ℝ Q)
  let w := fun i => Q (v i)
  let e := Q.isometryEquivWeightedSumSquares v hv
  let r := fun i => √(w i) • ((LinearMap.proj i).comp e.toLinearEquiv.toLinearMap)
  let L := fun i => (r i).toAddMonoidHom.comp T
  refine ⟨L,⟨fun i => ht.2 (r i),fun i m hm => ?_⟩,?_⟩
  · change r i (T m) = _
    rw [ht.1 m hm,map_zero]
  · intro z
    rw [← e.map_app (T z),QuadraticMap.weightedSumSquares_apply,squares]
    apply Finset.sum_congr rfl
    intro i _
    change w i * (e (T z) i * e (T z) i) = (√(w i) * e (T z) i)^2
    rw [mul_pow,sq_sqrt (hn (v i)),pow_two]

theorem increase_quadratic (h : CellLaw μ Γ) {q : G → ℝ}
    (hq : QuadraticLaw μ Γ q) {F : G →+ ℝ} (hf : Character Γ F)
    (T : G →+ X) (ht : Readable Γ T)
    (Q : QuadraticForm ℝ X) (hn : ∀ x, 0 ≤ Q x) :
    Improves μ F (gauss q) (gauss fun z => q z + Q (T z)) := by
  obtain ⟨L,hl,he⟩ := as_squares T ht Q hn
  simpa only [he,one_mul] using add_squares h hq hf hl Finset.univ one_pos

theorem quadratic_comparison (h : CellLaw μ Γ) {F : G →+ ℝ} (hf : Character Γ F)
    (T : G →+ X) (ht : Readable Γ T)
    (P Q : QuadraticForm ℝ X) (hp : ∀ x, 0 ≤ P x) (hle : ∀ x, P x ≤ Q x)
    (hi : Integrable (gauss fun z => P (T z)) μ) :
    Improves μ F (gauss fun z => P (T z)) (gauss fun z => Q (T z)) := by
  obtain ⟨L,hl,he⟩ := as_squares T ht P hp
  have hq : QuadraticLaw μ Γ (fun z => P (T z)) := by
    simp_rw [he] at hi ⊢
    simpa only [one_mul] using hl.law Finset.univ 1 (by simpa only [one_mul] using hi)
  have hr := increase_quadratic h hq hf T ht (Q-P) (fun x => sub_nonneg.mpr (hle x))
  simpa using hr

end Melting
