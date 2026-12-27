import Melting.Lower.Threshold
import Melting.Pinning

namespace Melting

/-- The hexatic and solid lower bounds, and the bulk positional upper bound. -/
theorem l : L := Lower.lower_of_pinning pinning

end Melting
