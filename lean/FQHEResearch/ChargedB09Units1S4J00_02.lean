import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_4_0 :
    agrees (unit 4 0) (shells 14 ((0:ℤ)-4)) (unitExpansion1 4 0) = true := by
  decide +kernel

theorem units1_cell_4_1 :
    agrees (unit 4 1) (shells 14 ((1:ℤ)-4)) (unitExpansion1 4 1) = true := by
  decide +kernel

theorem units1_cell_4_2 :
    agrees (unit 4 2) (shells 14 ((2:ℤ)-4)) (unitExpansion1 4 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
