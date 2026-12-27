import Melting.PathLower
import Melting.Interface

namespace Melting

theorem disclination_free (hu : U) : FixedCost₀ ∧ FixedK₀ :=
  let hk := fixedK_of_upper hu pathLower
  ⟨fixedCost_of_fixedK hk,hk⟩

theorem assemble (hu : U) (hl : L) (hh : H) (hv : Volume)
    (hc : FiniteComparison) (hp : Pinning) : Theorem1 :=
  theorem1_of_blocks hu hl hh hv ⟨hc,hp,pathLower⟩

end Melting
