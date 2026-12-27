import Melting.Statement

/-! The four estimates behind Theorem 1 and the comparison inequalities, as propositions. -/
noncomputable section
open Orientation MeasureTheory Real
namespace Melting

/-- §4, after pinning the disclination variables. -/
def U : Prop :=
  ∀ K₀ : ℝ, 0 < K₀ → ∃ b₀ : ℝ, 0 < b₀ ∧
    ∀ K, 0 < K → K ≤ K₀ → ∀ β, 0 < β → β ≤ b₀ → ∀ δ, Valid δ →
      (∀ v, Wave v → ExpUpper (Bulk δ) (Gv₀ (K/β) β v)) ∧
      ∀ α, α ≠ 0 → PowUpper (Bulk δ) (Gα₀ (K/β) β α)

def OnePoint (w E β : ℝ) : Prop :=
  ∀ Λ, IsBox Λ → ∀ x ∈ Λ, 1/2 ≤ expect Λ w E β (single x)

/-- §§5–6. Costs and inverse temperature are chosen after the absolute thresholds. -/
def L : Prop :=
  ∃ Kstar Cstar Bs : ℝ, 0 < Kstar ∧ 0 < Cstar ∧ 0 < Bs ∧
    ∀ w E β : ℝ, 0 < w → 0 < E → 0 < β →
    (Kstar ≤ β*w → Cstar * (1 + log (2 + √(Kstar/β))) ≤ β*E →
      ∀ δ, Valid δ → PowLower (Bulk δ) (Gθ w E β)) ∧
    (Bs ≤ β * min 1 (min w E) → OnePoint w E β ∧
      ∀ δ, Valid δ → Ordered (Bulk δ) (Gθ w E β) ∧
        ∀ v, Wave v → PowLower (Bulk δ) (Gv w E β v) ∧ PowUpper (Bulk δ) (Gv w E β v))

/-- §7.2. The temperature criterion does not depend on the slip cost. -/
def H : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w E β : ℝ, 0 < w → 0 < E → 0 < β →
    β * (1+E) < ε → ∀ δ, Valid δ → Liquid (Bulk δ) (Gθ w E β) (Gv w E β)

/-- §8.1. Use one state for all characters and all fixed separations.
Only the solid needs the one-point hypothesis. -/
def Volume : Prop :=
  ∀ w E β : ℝ, 0 < w → 0 < E → 0 < β → ∀ δ, Valid δ →
    ∃ μ, Gibbs w E β μ ∧ TI μ ∧
      (OnePoint w E β → Broken μ) ∧
      (Solid (Bulk δ) (Gθ w E β) (Gv w E β) → Solid AllPairs (Ainf μ) (Xinf μ)) ∧
      (Hexatic (Bulk δ) (Gθ w E β) (Gv w E β) → Hexatic AllPairs (Ainf μ) (Xinf μ)) ∧
      (Liquid (Bulk δ) (Gθ w E β) (Gv w E β) → Liquid AllPairs (Ainf μ) (Xinf μ))

/-- §3.1 and the pinned limit E → ∞. -/
def Pinning : Prop :=
  ∀ w E β : ℝ, 0 < w → 0 < E → 0 < β → ∀ Λ, IsBox Λ → ∀ x y,
    Gθ w E β Λ x y ≤ Gα₀ w β p Λ x y ∧
    ∀ v, Wave v → Gv w E β v Λ x y ≤ Gv₀ w β v Λ x y

/-- §3.2 plus the characteristic function lower estimate of §3.1. -/
def PathLower : Prop :=
  ∀ w β : ℝ, 0 < w → 0 < β → ∀ δ, Valid δ → ∀ α, α ≠ 0 →
    PowLower (Bulk δ) (Gα₀ w β α)

def Comparisons : Prop := FiniteComparison ∧ Pinning ∧ PathLower

end Melting
