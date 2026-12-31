import FQHEResearch.ChargedB09E1Data

namespace FQHEResearch.ChargedB09.Electronic.E1
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Split
theorem r1354 : run proofData.verify 1354 4 = true := by decide +kernel
theorem r1358 : run proofData.verify 1358 3 = true := by decide +kernel
end Split

end FQHEResearch.ChargedB09.Electronic.E1
