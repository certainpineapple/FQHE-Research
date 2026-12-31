import FQHEResearch.ChargedB09E0Data

namespace FQHEResearch.ChargedB09.Electronic.E0
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Split
theorem r1255 : run proofData.verify 1255 9 = true := by decide +kernel
theorem r1264 : run proofData.verify 1264 13 = true := by decide +kernel
end Split

end FQHEResearch.ChargedB09.Electronic.E0
