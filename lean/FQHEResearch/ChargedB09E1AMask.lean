import FQHEResearch.ChargedB09E1Data

namespace FQHEResearch.ChargedB09.Electronic.E1
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem allMasks : seen labels 1502 = masks 18 8 67 := by decide +kernel

end FQHEResearch.ChargedB09.Electronic.E1
