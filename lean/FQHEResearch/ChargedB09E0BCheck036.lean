import FQHEResearch.ChargedB09E0Data

namespace FQHEResearch.ChargedB09.Electronic.E0
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace SplitTailB
theorem r1478 : run proofData.verify 1478 2 = true := by decide +kernel
theorem r1480 : run proofData.verify 1480 2 = true := by decide +kernel
end SplitTailB

end FQHEResearch.ChargedB09.Electronic.E0
