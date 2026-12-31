import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_12_15 :
    agrees (unit 12 15) (shells 14 ((15:ℤ)-12)) (unitExpansion4 12 15) = true := by
  decide +kernel

theorem units4_cell_12_16 :
    agrees (unit 12 16) (shells 14 ((16:ℤ)-12)) (unitExpansion4 12 16) = true := by
  decide +kernel

theorem units4_cell_12_17 :
    agrees (unit 12 17) (shells 14 ((17:ℤ)-12)) (unitExpansion4 12 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
