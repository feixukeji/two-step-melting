import Melting.Statement

/-! Theorem 2 of “Two-step melting of a two-dimensional crystal”.
The displacement, charge, strain and Fourier conventions are those of
`Orientation.Statement`. The angular frequency here is 6. -/
noncomputable section
open Orientation Real Filter
open scoped Topology
namespace Melting
namespace Fine

def area : ℝ := √3 / 2
def eta₀ (w β : ℝ) := 18 / (π * area * w * β)
def error (C c β : ℝ) := C * exp (-c / β)

/-- Euclidean distance to exterior lattice sites. -/
def depth (Λ : Region) (x : T) : ℝ := sInf {d | ∃ z ∉ Λ, d = radius x z}
def separation (Λ : Region) (x y : T) :=
  min (radius x y) (depth Λ x + depth Λ y)

def Position (w β C c : ℝ) : Prop :=
  ∀ v, Wave v → ∀ Λ, IsBox Λ → ∀ x y,
    0 < Gv₀ w β v Λ x y ∧
    Gv₀ w β v Λ x y ≤ C * exp (-c * separation Λ x y / β)

def SixLower (w β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ Λ, IsBox Λ → ∀ x y,
    c * (2 + radius x y) ^ (-eta₀ w β) ≤ Gα₀ w β 6 Λ x y

def SixUpper (w β ε : ℝ) : Prop :=
  ∀ δ, Valid δ → ∃ C : ℝ, 0 < C ∧ ∀ Λ x y, Bulk δ Λ x y →
    Gα₀ w β 6 Λ x y ≤ C * (2 + radius x y) ^ (-(1-ε) * eta₀ w β)

/-- All translates of equal-side boxes, with `n + 1` sites on each side. -/
def box (x : T) (n : ℕ) : Region :=
  Finset.Icc x.1 (x.1 + n) ×ˢ Finset.Icc x.2 (x.2 + n)

def BoxLimit {X : Type} [TopologicalSpace X] (f : Region → X) (a : X) : Prop :=
  ∀ x : ℕ → T, Tendsto (fun n => f (box (x n) n)) atTop (𝓝 a)

def response (w β : ℝ) (F : Strain) (Λ : Region) :=
  deriv (deriv (freeEnergy Λ (quadratic w) β F)) 0

def Elastic (w β : ℝ) : Prop :=
  ∀ F, (∀ Λ, IsBox Λ → ContDiff ℝ 2 (freeEnergy Λ (quadratic w) β F)) ∧
    BoxLimit (response w β F) 0

abbrev Mat := Matrix Axis Axis ℂ

/-- `qHat` uses the positive phase at each face center, `S` divides by
the number of sites. The zero-frequency value is excluded from both limits. -/
def spectrum (w β : ℝ) (k : V) (Λ : Region) : Mat :=
  S Λ (gibbs Λ (quadratic w) β) k

def longitudinal (w β χ : ℝ) (k : V) : Mat := Matrix.of fun i j =>
  ((χ / (β*w) * (coord k i * coord k j / Orientation.sq k) : ℝ) : ℂ)

def component (M : Mat) (e : V) : ℂ :=
  ∑ i, ∑ j, (coord e i : ℂ) * M i j * (coord e j : ℂ)

def Transverse (C β : ℝ) (M : Mat) (k : V) : Prop :=
  ∀ e, Orientation.sq e = 1 → dot e k = 0 →
    ‖component M e‖ ≤ C * Orientation.sq k / β

def Spectrum (w β C ε : ℝ) : Prop :=
  ∃ χ : ℝ, 1 - ε ≤ χ ∧ χ ≤ 1 ∧ ∃ Svol : V → Mat,
    (∀ᶠ k in 𝓝[≠] (0 : V), BoxLimit (spectrum w β k) (Svol k) ∧
      Transverse C β (Svol k) k) ∧
    ∀ i j, Tendsto (fun k => Svol k i j - longitudinal w β χ k i j)
      (𝓝[≠] (0 : V)) (𝓝 0)

end Fine

/-- The cost is fixed before any temperature threshold or decay constant.
The same constants may be used by enlarging `C` and decreasing `c` and `b`. -/
def Theorem2 : Prop :=
  ∀ w : ℝ, 0 < w → ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
    ∀ β : ℝ, 0 < β → β ≤ b →
      let ε := Fine.error C c β
      ε < 1 ∧ Fine.Position w β C c ∧ Fine.SixLower w β ∧
      Fine.SixUpper w β ε ∧ Fine.Elastic w β ∧ Fine.Spectrum w β C ε

end Melting
