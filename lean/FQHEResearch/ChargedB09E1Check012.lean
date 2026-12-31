import FQHEResearch.ChargedB09E1Data

namespace FQHEResearch.ChargedB09.Electronic.E1
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace SplitTailB
theorem r1422 : run proofData.verify 1422 3 = true := by decide +kernel
theorem r1425 : run proofData.verify 1425 3 = true := by decide +kernel
end SplitTailB

end FQHEResearch.ChargedB09.Electronic.E1
