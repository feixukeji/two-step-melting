import Orientation.Normalization
import Orientation.Potential
import Orientation.Gauge

/-! Coordinates of the triangular crystal with two integer gauges. -/
noncomputable section
open Orientation MeasureTheory Real
namespace Melting

def IsBox (Λ : Region) : Prop :=
  Λ.Nonempty ∧ ∃ l r d u : ℤ, ∀ i j : ℤ, (i,j) ∈ Λ ↔ l ≤ i ∧ i ≤ r ∧ d ≤ j ∧ j ≤ u

/-- Integer matrix of √3 J in the lattice basis. -/
def R (x : T) : T := (-x.1 - 2*x.2, 2*x.1 + x.2)
def base (f : Face) := if f.2 then f.1 else f.1 + b
def p : ℝ := 2 * π / √3
abbrev Config := State × (Edge → ℤ)
def gaugeM (m : T → T) (z : Config) : Config :=
  ((fun x => z.1.1 x + (((m x).1,(m x).2) : V),
    fun e => z.1.2 e + (m (head e) - m (tail e))), z.2)
def gaugeN (n : T → ℤ) (z : Config) : Config :=
  ((z.1.1, fun e => z.1.2 e - n (tail e) • R (head e - tail e)),
   fun e => z.2 e + (n (head e) - n (tail e)))

def c (z : Config) := curl z.2
def burgers (z : Config) := curl fun e => z.1.2 e - z.2 e • R (head e)
def Q (z : Config) (f : Face) := burgers z f + c z f • R (base f)

/-- Real extension, using origin-referred curl plus the face correction. -/
def localQ (X : Edge → V) (s : Edge → ℝ) (f : Face) :=
  -curl (fun e => X e + s e • lat (R (head e))) f + curl s f • lat (R (base f))
def action (Λ : Region) (w E : ℝ) (X : Edge → V) (s : Edge → ℝ) :=
  (∑ e ∈ edges Λ, P X e ^ 2) / 2 +
  w * (∑ f ∈ faces Λ, sq (localQ X s f)) + E * ∑ f ∈ faces Λ, curl s f ^ 2
def energy (Λ : Region) (w E : ℝ) (z : Config) :=
  action Λ w E (B z.1) (fun e => z.2 e)
def weight (Λ : Region) (w E β : ℝ) (z : Config) := exp (-β * energy Λ w E z)

def endpoint (X : Edge → V) (s : Edge → ℝ) (e : Edge) (x : T) :=
  dot (J (dir e)) (X e) + if x = head e then √3 * s e else 0
def angle (X : Edge → V) (s : Edge → ℝ) (x : T) :=
  (∑ e ∈ starEdges x, endpoint X s e x) / 6
def g (X : Edge → V) (s : Edge → ℝ) (e : Edge) :=
  angle X s (head e) - angle X s (tail e) - √3 * s e
def Ω (z : Config) := angle (B z.1) (fun e => z.2 e)
def theta (x y : T) (z : Config) := cos (p * (Ω z x - Ω z y))
def single (x : T) (z : Config) := cos (p * Ω z x)
def pos (v : V) (x y : T) (z : Config) := position v x y z.1

/-- The forest directed east from every interior site ends at the exterior root.
Only the remaining edges receive independent angular integers. -/
def free (Λ : Region) := (edges Λ).filter fun e => ¬(e.2 = 0 ∧ e.1 ∈ Λ)
abbrev Turns (Λ : Region) := ↥(free Λ) → ℤ
abbrev Discrete (Λ : Region) := Slip Λ × Turns Λ
abbrev Draw (Λ : Region) := Discrete Λ × Disp Λ
def ref (Λ : Region) : Measure (Draw Λ) := Measure.count.prod (volume.restrict (cell Λ))
def draw (Λ : Region) (z : Config) (t : Draw Λ) : Config :=
  (fill Λ z.1 (t.1.1,t.2), fun e =>
    if h : e ∈ free Λ then t.1.2 ⟨e,h⟩ else if e ∈ edges Λ then 0 else z.2 e)
def ρ (Λ : Region) (w E β : ℝ) (z : Config) (t : Draw Λ) :=
  weight Λ w E β (draw Λ z t)
def massAt (Λ : Region) (w E β : ℝ) (z : Config) :=
  ∫ t, ρ Λ w E β z t ∂ref Λ
def partition (Λ : Region) (w E β : ℝ) := (√3/2)^Λ.card * massAt Λ w E β 0
def expect (Λ : Region) (w E β : ℝ) (F : Config → ℝ) :=
  (∫ t, ρ Λ w E β 0 t * F (draw Λ 0 t) ∂ref Λ) / massAt Λ w E β 0

lemma lat_R (x : T) : lat (R x) = √3 • J (lat x) := by
  ext <;> simp [R,lat,cart,J]
  · linear_combination (x.2 / 2 : ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  · ring

lemma lat_zsmul (n : ℤ) (x : T) : lat (n • x) = (n:ℝ) • lat x := by
  ext <;> simp [lat,cart] <;> ring

lemma curl_cast (s : Edge → ℤ) (f : Face) :
    curl (fun e => (s e : ℝ)) f = ((curl s f : ℤ) : ℝ) := by
  unfold curl
  split <;> simp

lemma localQ_eq (z : Config) (f : Face) :
    localQ (B z.1) (fun e => z.2 e) f = lat (Q z f) := by
  rw [localQ, curl_cast, Q, lat_add, lat_zsmul]
  congr 1
  let y : State := (z.1.1,fun e => z.1.2 e - z.2 e • R (head e))
  have he : (fun e => B z.1 e + (z.2 e : ℝ) • lat (R (head e))) = B y := by
    funext e
    change d (u z.1) e - lat (z.1.2 e) + _ = d (u z.1) e - lat (_ - _)
    rw [lat_sub,lat_zsmul]
    abel
  rw [he,curl_B,neg_neg]
  rfl

end Melting
