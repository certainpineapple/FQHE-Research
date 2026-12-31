import FQHEResearch.ChargedB09E1Data

namespace FQHEResearch.ChargedB09.Electronic.E1
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Split
theorem r1120 : run proofData.verify 1120 39 = true := by decide +kernel
theorem r1159 : run proofData.verify 1159 20 = true := by decide +kernel
end Split

end FQHEResearch.ChargedB09.Electronic.E1
