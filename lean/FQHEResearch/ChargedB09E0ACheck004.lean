import FQHEResearch.ChargedB09E0Data

namespace FQHEResearch.ChargedB09.Electronic.E0
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Split
theorem r320 : run proofData.verify 320 80 = true := by decide +kernel
theorem r400 : run proofData.verify 400 80 = true := by decide +kernel
end Split

end FQHEResearch.ChargedB09.Electronic.E0
