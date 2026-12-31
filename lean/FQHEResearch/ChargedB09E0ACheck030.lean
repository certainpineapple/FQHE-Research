import FQHEResearch.ChargedB09E0Data

namespace FQHEResearch.ChargedB09.Electronic.E0
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Split
theorem r1334 : run proofData.verify 1334 6 = true := by decide +kernel
theorem r1340 : run proofData.verify 1340 5 = true := by decide +kernel
end Split

end FQHEResearch.ChargedB09.Electronic.E0
