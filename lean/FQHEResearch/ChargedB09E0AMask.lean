import FQHEResearch.ChargedB09E0Data

namespace FQHEResearch.ChargedB09.Electronic.E0
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem allMasks : seen labels 1514 = masks 18 8 68 := by decide +kernel

end FQHEResearch.ChargedB09.Electronic.E0
