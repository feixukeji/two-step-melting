import Melting.Main
import Melting.Lower.Result
import Melting.Infinite.Volume
import Melting.Upper.Shift

namespace Melting

/-- Theorem 1 of the paper, given the upper bounds of §4 for the sector without disclinations. -/
theorem theorem1_of_u (hu : U) : Theorem1 := theorem1_of_ulv hu l volume

/-- Theorem 1 of the paper. -/
theorem two_step_melting : Theorem1 := theorem1_of_u u

end Melting
