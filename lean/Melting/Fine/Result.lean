import Melting.Fine.Common
import Melting.Fine.Paths
import Melting.Fine.Scalar.Result

/-! Theorem 2 and the finite-box formula for its longitudinal coefficient. -/
namespace Melting

/-- Theorem 2 of the paper, at fixed positive quadratic core cost. -/
theorem fine : Melting.Theorem2 := (Fine.combine Fine.oscillation).1

/-- The coefficient from (11.12) satisfies the bounds and gives the
directional asymptotic of (1.10) for the same finite-box structure factor. -/
theorem fine_formula : Fine.ExplicitSpectrum := (Fine.combine Fine.oscillation).2

end Melting
