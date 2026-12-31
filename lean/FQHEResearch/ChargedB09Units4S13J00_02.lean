import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_13_0 :
    agrees (unit 13 0) (shells 14 ((0:ℤ)-13)) (unitExpansion4 13 0) = true := by
  decide +kernel

theorem units4_cell_13_1 :
    agrees (unit 13 1) (shells 14 ((1:ℤ)-13)) (unitExpansion4 13 1) = true := by
  decide +kernel

theorem units4_cell_13_2 :
    agrees (unit 13 2) (shells 14 ((2:ℤ)-13)) (unitExpansion4 13 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
