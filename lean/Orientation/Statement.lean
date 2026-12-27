import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Triangular crystal, Theorem 1
All physical lengths below use the Euclidean scalar product. Displacements are
stored in lattice coordinates. The Jacobian in Z converts to physical area.
The last definition is the proposition to be proved.
-/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace Orientation

abbrev T := ℤ × ℤ
abbrev V := ℝ × ℝ
abbrev Edge := T × Fin 3
abbrev Face := T × Bool
abbrev Region := Finset T
abbrev Core := T → ℝ≥0∞
abbrev Strain := Matrix (Fin 2) (Fin 2) ℝ

def a : T := (1,0)
def b : T := (0,1)
def cart (z : V) : V := (z.1 + z.2 / 2, √3 * z.2 / 2)
def lat (x : T) : V := cart (x.1,x.2)
def dot (v w : V) := v.1*w.1 + v.2*w.2
def sq (v : V) := dot v v
def J (v : V) : V := (-v.2,v.1)
def radius (x y : T) := √(sq (lat x - lat y))
def reciprocal (v : V) : Prop :=
  (∃ m : ℤ, dot v (lat a) = 2 * π * m) ∧ (∃ n : ℤ, dot v (lat b) = 2 * π * n)

-- The third edge starts at x+a. Both face circulations are counterclockwise.
def tail (e : Edge) := if e.2 = 2 then e.1 + a else e.1
def head (e : Edge) := if e.2 = 0 then e.1 + a else e.1 + b
def dir (e : Edge) := lat (head e - tail e)
def center (f : Face) : V :=
  lat f.1 + (if f.2 then (1:ℝ)/3 else 2/3) • lat (a+b)

def starEdges (x : T) : Finset Edge :=
  {(x,0),(x,1),(x-a,2),(x-a,0),(x-b,1),(x-b,2)}
def starFaces (x : T) : Finset Face :=
  {(x,true),(x-a,true),(x-b,true),(x-a-b,false),(x-b,false),(x-a,false)}
def edges (Λ : Region) := Λ.biUnion starEdges
def faces (Λ : Region) := Λ.biUnion starFaces

def d (u : T → V) (e : Edge) := u (head e) - u (tail e)
def curl {M : Type} [AddCommGroup M] (X : Edge → M) (f : Face) : M :=
  let x := f.1
  if f.2 then X (x,0) + X (x,2) - X (x,1)
  else X (x+a,1) - X (x+b,0) - X (x,2)

def dual (h : Face → V) (e : Edge) : V :=
  let x := e.1
  if e.2 = 0 then h (x,true) - h (x-b,false)
  else if e.2 = 1 then h (x-a,false) - h (x,true)
  else h (x,true) - h (x,false)

-- z in [0,1)² is a representative of the vertex torus, m is the slip.
abbrev State := (T → V) × (Edge → T)
def u (s : State) (x : T) := cart (s.1 x)
def B (s : State) (e : Edge) := d (u s) e - lat (s.2 e)
def P (X : Edge → V) (e : Edge) := dot (dir e) (X e)
def q (s : State) : Face → T := curl s.2
def admissibleCore (w₀ : ℝ) (w : Core) : Prop :=
  0 < w₀ ∧ w 0 = 0 ∧ (∀ m, w (-m) = w m) ∧
  ∀ m, ENNReal.ofReal (w₀ * sq (lat m)) ≤ w m

def strain (F : Strain) (e : Edge) : ℝ :=
  let v := dir e
  dot v (F 0 0*v.1 + F 0 1*v.2, F 1 0*v.1 + F 1 1*v.2)
def symSq (F : Strain) :=
  ∑ i, ∑ j, ((F i j + F j i) / 2)^2

def elastic (Λ : Region) (F : Strain) (t : ℝ) (s : State) :=
  (∑ e ∈ edges Λ, (P (B s) e + t * strain F e)^2) / 2
def cores (Λ : Region) (w : Core) (s : State) := ∑ f ∈ faces Λ, w (q s f)
def energy (Λ : Region) (w : Core) (s : State) : ℝ≥0∞ :=
  ENNReal.ofReal (elastic Λ 0 0 s) + cores Λ w s
def weight (Λ : Region) (w : Core) (β : ℝ) (F : Strain) (t : ℝ) (s : State) : ℝ :=
  if cores Λ w s = ⊤ then 0
  else exp (-β * (elastic Λ F t s + (cores Λ w s).toReal))

abbrev Slip (Λ : Region) := ↥(edges Λ) → T
abbrev Disp (Λ : Region) := ↥Λ → V
abbrev Sample (Λ : Region) := Slip Λ × Disp Λ
def unitCell := Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1
def cell (Λ : Region) : Set (Disp Λ) := {z | ∀ i, z i ∈ unitCell}
def reference (Λ : Region) : Measure (Sample Λ) :=
  Measure.count.prod (volume.restrict (cell Λ))

def fill (Λ : Region) (s : State) (p : Sample Λ) : State :=
  (fun x => if h : x ∈ Λ then p.2 ⟨x,h⟩ else s.1 x,
   fun e => if h : e ∈ edges Λ then p.1 ⟨e,h⟩ else s.2 e)
def density (Λ : Region) (w : Core) (β : ℝ) (F : Strain) (t : ℝ)
    (s : State) (p : Sample Λ) := weight Λ w β F t (fill Λ s p)

def mass (Λ : Region) (w : Core) (β : ℝ) (F : Strain) (t : ℝ) (s : State) :=
  ∫ p, density Λ w β F t s p ∂reference Λ
def Z (Λ : Region) (w : Core) (β : ℝ) (F : Strain) (t : ℝ) :=
  (√3 / 2)^Λ.card * mass Λ w β F t 0
def freeEnergy (Λ : Region) (w : Core) (β : ℝ) (F : Strain) (t : ℝ) :=
  -log (Z Λ w β F t) / (β * Λ.card)
abbrev Expectation := (State → ℝ) → ℝ
def resample (Λ : Region) (w : Core) (β : ℝ) (s : State) : Expectation :=
  fun g => (∫ p, density Λ w β 0 0 s p * g (fill Λ s p) ∂reference Λ) /
    mass Λ w β 0 0 s
def gibbs (Λ : Region) (w : Core) (β : ℝ) := resample Λ w β 0

/-- Absolute integrability to every polynomial order in the slips.
The displacement coordinates are bounded on the integration cell. -/
def Normalized (Λ : Region) (w : Core) (β : ℝ) : Prop :=
  ∀ F t, 0 < Z Λ w β F t ∧ ∀ n : ℕ,
    Integrable (fun p : Sample Λ => density Λ w β F t 0 p * (1 + ‖p.1‖)^n) (reference Λ)

def omega (x : T) (s : State) :=
  (∑ e ∈ starEdges x, dot (J (dir e)) (B s e)) / 6
def orient₁ (x : T) (s : State) := cos (6 * omega x s)
def orient₂ (x y : T) (s : State) := cos (6 * (omega x s - omega y s))
def position (v : V) (x y : T) (s : State) := cos (dot v (u s x - u s y))

-- A finite test is an arbitrary function restricted to a specified finite set.
def edgeTest (D : Finset Edge) (G : Edge → V) (s : State) :=
  ∑ e ∈ D, dot (G e) (B s e)
def faceTest (D : Finset Face) (h : Face → V) (s : State) :=
  ∑ f ∈ D, dot (h f) (lat (q s f))
def dualSq (D : Finset Face) (h : Face → V) :=
  ∑ᶠ e : Edge, sq (dual ((D : Set Face).indicator h) e)

def EdgeBound (E : Expectation) (C β : ℝ) : Prop :=
  ∀ D G, E (fun s => edgeTest D G s ^ 2) ≤ C / β * ∑ e ∈ D, sq (G e)
def OrientationBound (E : Expectation) (C β : ℝ) : Prop :=
  ∀ x y, E (fun s => omega x s ^ 2) ≤ C / β ∧
    1 - C / β ≤ E (orient₁ x) ∧ 1 - C / β ≤ E (orient₂ x y)
def ChargeBound (E : Expectation) (ε : ℝ) : Prop :=
  ∀ D h, E (fun s => faceTest D h s ^ 2) ≤ ε * dualSq D h

abbrev Axis := Fin 2
abbrev Pol := Axis → ℂ
def coord (v : V) (i : Axis) := if i = 0 then v.1 else v.2
def phase (r : ℝ) := Complex.exp (r * Complex.I)
def qHat (Λ : Region) (k : V) (s : State) (i : Axis) :=
  ∑ f ∈ faces Λ, phase (dot k (center f)) * (coord (lat (q s f)) i : ℂ)
def cexpect (E : Expectation) (f : State → ℂ) : ℂ :=
  ⟨E (fun s => (f s).re), E (fun s => (f s).im)⟩
def S (Λ : Region) (E : Expectation) (k : V) : Matrix Axis Axis ℂ :=
  Matrix.of fun i j => cexpect E (fun s => qHat Λ k s i * star (qHat Λ k s j)) / Λ.card

def MatrixBound (M : Matrix Axis Axis ℂ) (r : ℝ) : Prop :=
  ∀ ξ : Pol, let z := ∑ i, ∑ j, star (ξ i) * M i j * ξ j
             z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ r * ∑ i, ‖ξ i‖^2
def SpectrumBound (Λ : Region) (E : Expectation) (C ε : ℝ) : Prop :=
  ∀ k, MatrixBound (S Λ E k) (C * ε * sq k)

def clearance (Λ : Region) (x : T) (r : ℝ) : Prop :=
  ∀ z, z ∉ Λ → r ≤ radius x z
abbrev Prefactor := ℝ → V → ℝ
def PositionBound (E : Expectation) (C c β : ℝ) (K : Prefactor)
    (bulk : T → ℝ → Prop) : Prop :=
  ∀ v, reciprocal v → v ≠ 0 → ∀ x y, 1 ≤ radius x y →
    (2 + radius x y) ^ (-C * sq v / β) ≤ E (position v x y) ∧
    ∀ δ : ℝ, 0 < δ → (bulk x (δ * radius x y) ∨ bulk y (δ * radius x y)) →
      E (position v x y) ≤ K δ v * (2 + radius x y) ^ (-c * sq v / β)

def Response (Λ : Region) (w : Core) (β C ε : ℝ) : Prop :=
  ∀ F, let f := freeEnergy Λ w β F
       let gap := (∑ e ∈ edges Λ, strain F e ^ 2) / Λ.card - deriv (deriv f) 0
       ContDiff ℝ 2 f ∧ 0 ≤ gap ∧ gap ≤ C * β * ε * symSq F

-- Infinite volume in Borel representatives of the torus. Outside the resampled
-- vertices and incident edges the configuration is unchanged.
def allowed (w : Core) (s : State) : Prop :=
  (∀ x, s.1 x ∈ unitCell) ∧ (∀ f, w (q s f) ≠ ⊤)
def DLR (μ : Measure State) (w : Core) (β : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ s ∂μ, allowed w s) ∧
  ∀ Λ : Region, Λ.Nonempty →
    (∀ᵐ s ∂μ, 0 < mass Λ w β 0 0 s ∧
      Integrable (density Λ w β 0 0 s) (reference Λ)) ∧
    ∀ g : State → ℝ, Measurable g → (∃ R : ℝ, ∀ s, |g s| ≤ R) →
      Integrable (fun s => resample Λ w β s g) μ ∧
      (∫ s, resample Λ w β s g ∂μ) = ∫ s, g s ∂μ
def shift (z : T) (s : State) : State :=
  (fun x => s.1 (x+z), fun e => s.2 (e.1+z,e.2))
def latticeCoords (v : V) : V := (v.1 - v.2 / √3, 2 * v.2 / √3)
def winding (t : ℝ) (s : State) (x : T) : T :=
  let r := s.1 x + latticeCoords (t • J (lat x))
  (⌊r.1⌋,⌊r.2⌋)
def rotate (t : ℝ) (s : State) : State :=
  (fun x => let v := winding t s x
            s.1 x + latticeCoords (t • J (lat x)) - ((v.1:ℝ),(v.2:ℝ)),
   fun e => s.2 e - (winding t s (head e) - winding t s (tail e)))

-- R is the four-component second-moment spectral density in lattice coordinates.
-- Positive exponents in qHat correspond to negative exponents in inversion.
abbrev Channel := Bool × Axis
abbrev Spectral := V → Matrix Channel Channel ℂ
def freq (k : V) : V := (dot k (lat a), dot k (lat b))
def bz := Set.Ico (-π) π ×ˢ Set.Ico (-π) π
def channelQ (x : T) (i : Channel) (s : State) :=
  coord (lat (q s (x,i.1))) i.2
def netSpectrum (R : Spectral) (k : V) : Matrix Axis Axis ℂ :=
  Matrix.of fun i j => ∑ l : Bool, ∑ m : Bool,
    phase (dot k (center (0,l) - center (0,m))) * R (freq k) (l,i) (m,j)
def InfiniteSpectrum (μ : Measure State) (C ε : ℝ) : Prop :=
  ∃ R : Spectral,
    (∀ i j, IntegrableOn (fun θ => R θ i j) bz) ∧
    (∀ θ n m, R (θ + (2*π*(n:ℤ),2*π*(m:ℤ))) = R θ) ∧
    (∀ x : T, ∀ i j, ((∫ s, channelQ x i s * channelQ 0 j s ∂μ) : ℂ) =
      (∫ θ in bz, phase (-dot θ (x.1,x.2)) * R θ i j) / (2*(π:ℂ))^2) ∧
    ∀ᵐ k ∂(volume : Measure V), MatrixBound (netSpectrum R k) (C * ε * sq k)

def InfiniteState (w : Core) (β C c ε : ℝ) (K : Prefactor) : Prop :=
  ∃ μ : Measure State, DLR μ w β ∧ (∀ z, μ.map (shift z) = μ) ∧
    (∀ e, Integrable (fun s => sq (B s e)) μ) ∧
    (let E : Expectation := fun g => ∫ s, g s ∂μ
     EdgeBound E C β ∧ OrientationBound E C β ∧ ChargeBound E ε ∧
     InfiniteSpectrum μ C ε ∧ PositionBound E C c β K (fun _ _ => True) ∧
     0 < E (orient₁ 0)) ∧
    (∀ t, DLR (μ.map (rotate t)) w β) ∧ ∃ t, μ.map (rotate t) ≠ μ

def Theorem1 : Prop :=
  ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
  ∃ K : Prefactor, (∀ δ v, 0 < K δ v) ∧
  ∀ w₀ : ℝ, ∀ w : Core, admissibleCore w₀ w →
  let l := min 1 w₀
  ∀ β : ℝ, C₀ * l⁻¹ * log (2/l) ≤ β →
  let ε := C * exp (-c*l*β)
  (∀ Λ : Region, Λ.Nonempty →
    let E := gibbs Λ w β
    Normalized Λ w β ∧ EdgeBound E C β ∧ OrientationBound E C β ∧
    ChargeBound E ε ∧ SpectrumBound Λ E C ε ∧
    PositionBound E C c β K (clearance Λ) ∧ Response Λ w β C ε) ∧
  InfiniteState w β C c ε K

end Orientation
