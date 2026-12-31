import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_3_0 :
    agrees (unit 3 0) (shells 14 ((0:ℤ)-3)) (unitExpansion1 3 0) = true := by
  decide +kernel

theorem units1_cell_3_1 :
    agrees (unit 3 1) (shells 14 ((1:ℤ)-3)) (unitExpansion1 3 1) = true := by
  decide +kernel

theorem units1_cell_3_2 :
    agrees (unit 3 2) (shells 14 ((2:ℤ)-3)) (unitExpansion1 3 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
