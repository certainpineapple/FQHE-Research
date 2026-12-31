import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_13_15 :
    agrees (unit 13 15) (shells 14 ((15:ℤ)-13)) (unitExpansion4 13 15) = true := by
  decide +kernel

theorem units4_cell_13_16 :
    agrees (unit 13 16) (shells 14 ((16:ℤ)-13)) (unitExpansion4 13 16) = true := by
  decide +kernel

theorem units4_cell_13_17 :
    agrees (unit 13 17) (shells 14 ((17:ℤ)-13)) (unitExpansion4 13 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
