import Melting.Hot
import Melting.SectorResult

namespace Melting

/-- The remaining three inputs are the hexatic upper bounds, the separated
charge estimates, and the thermodynamic limit. -/
theorem theorem1_of_ulv (hu : U) (hl : L) (hv : Volume) : Theorem1 :=
  theorem1 hu hl Hot.liquid hv

end Melting
