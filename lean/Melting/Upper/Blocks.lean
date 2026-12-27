import Melting.Sector
import Melting.Lattice
import Melting.Upper.Source
import Melting.Upper.Tube

/-! The intermediate model after the second pinning and the quadratic comparison.
The hexagon contains only the strictly interior vertices. The product of the
convolutions is evaluated on integer face curls in the same tree-free coordinates
as Orientation.reference. -/
noncomputable section
open Orientation MeasureTheory Real
namespace Melting.Upper

def hex (m : ℕ) : Region :=
  ((Finset.Icc (-(m:ℤ)) m) ×ˢ (Finset.Icc (-(m:ℤ)) m)).filter fun i =>
    |i.1| < (m:ℤ) ∧ |i.2| < (m:ℤ) ∧ |i.1+i.2| < (m:ℤ)

def coarseWeight (L m : ℕ) (γ K : ℝ) (t : Sample (hex m)) :=
  let s := fill (hex m) 0 t
  exp (-(γ/2) * ((∑ e ∈ edges (hex m), P (B s) e ^ 2) +
    ∑ f ∈ faces (hex m), Orientation.sq (lat (q s f)))) *
    ∏ f ∈ faces (hex m), W (1+K) (L^2) (q s f)

def coarse (L m : ℕ) (γ K : ℝ) (F : State → ℝ) :=
  (∫ t, coarseWeight L m γ K t * F (fill (hex m) 0 t) ∂reference (hex m)) /
    (∫ t, coarseWeight L m γ K t ∂reference (hex m))

def cPos (L m : ℕ) (γ K : ℝ) (v : V) :=
  coarse L m γ K (fun s => cos (dot v (u s 0)))
def cAng (L m : ℕ) (γ K α : ℝ) :=
  coarse L m γ K (fun s => cos (α * omega 0 s / L))

def side (L : ℕ) (δ r : ℝ) := ⌊δ*r/(3*L)⌋₊

/-- §4.1. It suffices to do the comparison when the center star and
the pinned second star are separated. M is allowed to depend on L only. -/
def BlockComparison : Prop :=
  ∀ L : ℕ, 0 < L → ∃ M : ℝ, 0 ≤ M ∧
    ∀ γ K β : ℝ, 0 < γ → 0 < K → 0 < β → β*M ≤ min γ 2 →
    ∀ δ, Valid δ → ∀ Λ x y, Bulk δ Λ x y →
    ∀ m, m = side L δ (radius x y) → 2 ≤ m →
      (∀ v, Wave v → Gv₀ (K/β) β v Λ x y ≤ cPos L m γ K v) ∧
      ∀ α, Gα₀ (K/β) β α Λ x y ≤ cAng L m γ K α

abbrev Field (m : ℕ) := ↥(edges (hex m)) → V

/-- The real source expansion after integrating out the covered lifts.
The positive common factor can be incorporated into the measure on Y. -/
def SourceExpansion (m : ℕ) (r G : ℝ) : Prop :=
  ∃ (P : Type) (_ : DecidableEq P) (A : Tree.Polymer P T) (D : Finset P)
      (μ : Measure (Field m)) (w : Field m → P → ℝ) (v : Field m → P → ℂ),
    A.Small D (1/8) ∧ (∀ i, (A.sites i).Nonempty) ∧
    (∀ Y i, |w Y i| ≤ A.bound i) ∧ (∀ Y i, ‖v Y i‖ ≤ A.bound i) ∧
    (∀ Y, ∀ i ∈ A.atSite D 0, v Y i ≠ 0 → r ≤ A.size i) ∧
    Integrable (fun Y => A.Z (w Y) D) μ ∧ 0 < (∫ Y, A.Z (w Y) D ∂μ) ∧
    G = (∫ Y, (∑ i ∈ A.atSite D 0, v Y i *
      (A.Z (w Y) (A.away D i) : ℂ)).re ∂μ) / (∫ Y, A.Z (w Y) D ∂μ)

theorem SourceExpansion.bound {m : ℕ} {r G : ℝ} (h : SourceExpansion m r G) :
    G ≤ (1/8)*exp (-7*r) := by
  obtain ⟨P,dec,A,D,μ,w,v,hd,hs,hw,hv,hr,hi,hp,rfl⟩ := h
  apply (div_le_iff₀ hp).mpr
  rw [← integral_const_mul]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  apply Filter.Eventually.of_forall
  intro Y
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans
    (source_component (hw Y) hs hd 0 (v Y) (hv Y) r (hr Y))

/-- The last angular inequality of §4.5. A positive s denotes |λ|;
the sign of λ has already been chosen to match α. -/
def inner (m : ℕ) : ℝ := 100 * (⌈10*log (2+m:ℝ)⌉₊ : ℝ)
def ShiftBound (L : ℕ) (γ K α : ℝ) :=
  ∃ C D ε : ℝ, 0 < C ∧ 0 < D ∧ 0 < ε ∧
    ∀ s : ℝ, 0 < s → s ≤ ε → ∃ m₀ : ℕ, ∀ m ≥ m₀,
      cAng L m γ K α ≤ C * ((m:ℝ)^(-(10:ℝ)) +
        exp (-(|α| *s/L)*log ((m:ℝ)/10/inner m) + D*s^2*(1+log m)))

/-- §4.3–5. Both estimates must use the same L and γ throughout the
whole interval of K. -/
def SmoothedBounds : Prop :=
  ∀ K₀ : ℝ, 0 < K₀ → ∃ L : ℕ, 0 < L ∧ ∃ γ : ℝ, 0 < γ ∧
    ∀ K, 0 < K → K ≤ K₀ →
      (∀ v, Wave v → ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
        SourceExpansion m (c*m) (cPos L m γ K v)) ∧
      ∀ α, α ≠ 0 → ShiftBound L γ K α

end Melting.Upper
