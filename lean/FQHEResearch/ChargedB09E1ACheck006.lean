import FQHEResearch.ChargedB09E1Data

namespace FQHEResearch.ChargedB09.Electronic.E1
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Split
theorem r480 : run proofData.verify 480 80 = true := by decide +kernel
theorem r560 : run proofData.verify 560 80 = true := by decide +kernel
end Split

end FQHEResearch.ChargedB09.Electronic.E1
