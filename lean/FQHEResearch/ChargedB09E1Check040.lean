import FQHEResearch.ChargedB09E1Data

namespace FQHEResearch.ChargedB09.Electronic.E1
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace SplitTailB
theorem r1499 : run proofData.verify 1499 2 = true := by decide +kernel
theorem r1501 : run proofData.verify 1501 1 = true := by decide +kernel
end SplitTailB

end FQHEResearch.ChargedB09.Electronic.E1
