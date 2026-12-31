import FQHEResearch.ChargedB09E1Data

namespace FQHEResearch.ChargedB09.Electronic.E1
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace SplitTailB
theorem r1463 : run proofData.verify 1463 2 = true := by decide +kernel
theorem r1465 : run proofData.verify 1465 2 = true := by decide +kernel
end SplitTailB

end FQHEResearch.ChargedB09.Electronic.E1
