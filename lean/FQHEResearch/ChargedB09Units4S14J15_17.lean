import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_14_15 :
    agrees (unit 14 15) (shells 14 ((15:ℤ)-14)) (unitExpansion4 14 15) = true := by
  decide +kernel

theorem units4_cell_14_16 :
    agrees (unit 14 16) (shells 14 ((16:ℤ)-14)) (unitExpansion4 14 16) = true := by
  decide +kernel

theorem units4_cell_14_17 :
    agrees (unit 14 17) (shells 14 ((17:ℤ)-14)) (unitExpansion4 14 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
