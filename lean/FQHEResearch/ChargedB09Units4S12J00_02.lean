import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_12_0 :
    agrees (unit 12 0) (shells 14 ((0:ℤ)-12)) (unitExpansion4 12 0) = true := by
  decide +kernel

theorem units4_cell_12_1 :
    agrees (unit 12 1) (shells 14 ((1:ℤ)-12)) (unitExpansion4 12 1) = true := by
  decide +kernel

theorem units4_cell_12_2 :
    agrees (unit 12 2) (shells 14 ((2:ℤ)-12)) (unitExpansion4 12 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
