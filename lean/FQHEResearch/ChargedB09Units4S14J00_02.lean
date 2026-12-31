import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_14_0 :
    agrees (unit 14 0) (shells 14 ((0:ℤ)-14)) (unitExpansion4 14 0) = true := by
  decide +kernel

theorem units4_cell_14_1 :
    agrees (unit 14 1) (shells 14 ((1:ℤ)-14)) (unitExpansion4 14 1) = true := by
  decide +kernel

theorem units4_cell_14_2 :
    agrees (unit 14 2) (shells 14 ((2:ℤ)-14)) (unitExpansion4 14 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
