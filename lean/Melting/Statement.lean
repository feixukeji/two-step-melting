import Melting.Normalization
import Mathlib.Data.EReal.Basic

/-! Theorem 1 of “Two-step melting of a two-dimensional crystal”.
All cost and temperature parameters are real. The only box-dependent objects
are the correlations and the bulk condition, never the decay constants. -/
noncomputable section
open Orientation MeasureTheory Real
open scoped ENNReal
namespace Melting

abbrev Corr := Region → T → T → ℝ
abbrev Scope := Region → T → T → Prop
def Valid (δ : ℝ) := 0 < δ ∧ δ ≤ 1
def Bulk (δ : ℝ) : Scope := fun Λ x y =>
  IsBox Λ ∧ 1 ≤ radius x y ∧ clearance Λ x (δ * radius x y) ∧ clearance Λ y (δ * radius x y)
def AllPairs : Scope := fun _ x y => 1 ≤ radius x y
def Wave (v : V) := reciprocal v ∧ v ≠ 0

def Gθ (w E β : ℝ) : Corr := fun Λ x y => expect Λ w E β (theta x y)
def Gv (w E β : ℝ) (v : V) : Corr := fun Λ x y => expect Λ w E β (pos v x y)
def quadratic (w : ℝ) : Core := fun t => ENNReal.ofReal (w * Orientation.sq (lat t))
def Gα₀ (w β α : ℝ) : Corr := fun Λ x y =>
  gibbs Λ (quadratic w) β (fun z => cos (α * (omega x z - omega y z)))
def Gv₀ (w β : ℝ) (v : V) : Corr := fun Λ x y =>
  gibbs Λ (quadratic w) β (position v x y)

def ExpUpper (D : Scope) (F : Corr) : Prop :=
  ∃ C t : ℝ, 0 < C ∧ 0 < t ∧ ∀ Λ x y, D Λ x y →
    F Λ x y ≤ C * exp (-t * radius x y)
def PowUpper (D : Scope) (F : Corr) : Prop :=
  ∃ C t : ℝ, 0 < C ∧ 0 < t ∧ ∀ Λ x y, D Λ x y →
    F Λ x y ≤ C * (2 + radius x y) ^ (-t)
def PowLower (D : Scope) (F : Corr) : Prop :=
  ∃ c t : ℝ, 0 < c ∧ 0 < t ∧ ∀ Λ x y, D Λ x y →
    c * (2 + radius x y) ^ (-t) ≤ F Λ x y
def Power (D : Scope) (F : Corr) : Prop :=
  ∃ c C a₁ a₂ : ℝ, 0 < c ∧ 0 < C ∧ 0 < a₁ ∧ a₁ ≤ a₂ ∧ ∀ Λ x y, D Λ x y →
    c * (2 + radius x y) ^ (-a₂) ≤ F Λ x y ∧
    F Λ x y ≤ C * (2 + radius x y) ^ (-a₁)
def Ordered (D : Scope) (F : Corr) : Prop :=
  ∀ Λ x y, D Λ x y → 1/2 ≤ F Λ x y
def Solid (D : Scope) (A : Corr) (X : V → Corr) :=
  Ordered D A ∧ ∀ v, Wave v → Power D (X v)
def Hexatic (D : Scope) (A : Corr) (X : V → Corr) :=
  Power D A ∧ ∀ v, Wave v → ExpUpper D (X v)
def Liquid (D : Scope) (A : Corr) (X : V → Corr) :=
  ExpUpper D A ∧ ∀ v, Wave v → ExpUpper D (X v)

def PositiveMono (F : ℝ → Corr) : Prop :=
  ∀ Λ, IsBox Λ → ∀ x y, (∀ β, 0 < β → 0 < F β Λ x y) ∧
    MonotoneOn (fun β => F β Λ x y) (Set.Ioi 0)
def FiniteComparison : Prop :=
  (∀ w E, 0 < w → 0 < E → PositiveMono (Gθ w E) ∧
    ∀ v, Wave v → PositiveMono (fun β => Gv w E β v)) ∧
  (∀ w, 0 < w → (∀ α, PositiveMono (fun β => Gα₀ w β α)) ∧
    ∀ v, Wave v → PositiveMono (fun β => Gv₀ w β v))

/-- The sup of all eventual lower bounds is the limit of the tail infima.
Use EReal to avoid any convention about an unbounded set of rates. -/
def TailBound (δ : ℝ) (F : Corr) (a : ℝ) :=
  ∃ l : ℝ, ∀ Λ x y, Bulk δ Λ x y → l ≤ radius x y → a ≤ F Λ x y
def tailInf (δ : ℝ) (F : Corr) : EReal :=
  ⨆ a : {a : ℝ // TailBound δ F a}, (a.val : EReal)
def m (δ : ℝ) (F : Corr) :=
  tailInf δ fun Λ x y => -log (F Λ x y) / radius x y
def o (δ w E β : ℝ) := tailInf δ (Gθ w E β)
def βliq (δ w E : ℝ) :=
  sSup {β : ℝ | 0 < β ∧ 0 < m δ (Gθ w E β)}
def βord (δ w E : ℝ) :=
  sInf {β : ℝ | 0 < β ∧ 0 < o δ w E β}

/- A Borel section of the infinite quotient. z.1.1 is the half-open
displacement representative. The second gauge puts Ω/√3 in [0,1).
The exterior stars must also be recomputed before this normalization. -/
def canonical (z : Config) := gaugeN (fun x => -⌊Ω z x / √3⌋) z
def representative (z : Config) :=
  (∀ x, z.1.1 x ∈ unitCell) ∧ ∀ x, Ω z x / √3 ∈ Set.Ico (0:ℝ) 1
def redraw (Λ : Region) (w E β : ℝ) (z : Config) (F : Config → ℝ) :=
  (∫ t, ρ Λ w E β z t * F (canonical (draw Λ z t)) ∂ref Λ) / massAt Λ w E β z
def translate (x : T) (z : Config) : Config :=
  (shift x z.1,fun e => z.2 (e.1+x,e.2))
def rotation (t : ℝ) (z : Config) := canonical (rotate t z.1,z.2)
def Gibbs (w E β : ℝ) (μ : Measure Config) :=
  IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, representative z) ∧
  ∀ Λ, IsBox Λ →
    (∀ᵐ z ∂μ, 0 < massAt Λ w E β z ∧ Integrable (ρ Λ w E β z) (ref Λ)) ∧
    ∀ F : Config → ℝ, Measurable F → (∃ M : ℝ, ∀ z, |F z| ≤ M) →
      Integrable (fun z => redraw Λ w E β z F) μ ∧
      (∫ z, redraw Λ w E β z F ∂μ) = ∫ z, F z ∂μ
def TI (μ : Measure Config) := ∀ x, μ.map (translate x) = μ
def Broken (μ : Measure Config) := ∃ t, μ.map (rotation t) ≠ μ
def Ainf (μ : Measure Config) : Corr := fun _ x y => ∫ z, theta x y z ∂μ
def Xinf (μ : Measure Config) (v : V) : Corr := fun _ x y => ∫ z, pos v x y z ∂μ

abbrev PhaseBound := Scope → Corr → (V → Corr) → Prop
def Row (P : PhaseBound) (w E β : ℝ) (breaks : Bool) :=
  (∀ δ, Valid δ → P (Bulk δ) (Gθ w E β) (Gv w E β)) ∧
  ∃ μ, Gibbs w E β μ ∧ TI μ ∧ P AllPairs (Ainf μ) (Xinf μ) ∧ (breaks = true → Broken μ)

def PhaseDiagram : Prop :=
  ∃ w E h u s : ℝ, 0 < w ∧ 0 < E ∧ 0 < h ∧ h < u ∧ u < 2*u ∧ 2*u < s ∧
  (∀ β, s < β → Row Solid w E β true) ∧
  (∀ β, u < β → β < 2*u → Row Hexatic w E β false) ∧
  (∀ β, 0 < β → β < h → Row Liquid w E β false) ∧
  (∀ δ, Valid δ → h ≤ βliq δ w E ∧ βliq δ w E ≤ u ∧
    2*u ≤ βord δ w E ∧ βord δ w E ≤ s)

def Hexatic₀ (w β : ℝ) :=
  ∀ δ, Valid δ → (∀ α, α ≠ 0 → Power (Bulk δ) (Gα₀ w β α)) ∧
    ∀ v, Wave v → ExpUpper (Bulk δ) (Gv₀ w β v)
def Solid₀ (w : ℝ) :=
  ∀ α : ℝ, ∃ s : ℝ, 0 < s ∧ ∀ β, s < β → ∀ δ, Valid δ →
    Solid (Bulk δ) (Gα₀ w β α) (Gv₀ w β)
def FixedCost₀ := ∀ w : ℝ, 0 < w → Solid₀ w ∧
  ∃ h : ℝ, 0 < h ∧ ∀ β, 0 < β → β < h → Hexatic₀ w β
def FixedK₀ := ∀ K₀ : ℝ, 0 < K₀ → ∃ b₀ : ℝ, 0 < b₀ ∧
  ∀ K, 0 < K → K ≤ K₀ → ∀ β, 0 < β → β ≤ b₀ → Hexatic₀ (K/β) β

def Theorem1 : Prop := FiniteComparison ∧ PhaseDiagram ∧ FixedCost₀ ∧ FixedK₀

end Melting
