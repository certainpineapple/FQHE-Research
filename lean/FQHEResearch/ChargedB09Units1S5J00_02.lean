import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_5_0 :
    agrees (unit 5 0) (shells 14 ((0:ℤ)-5)) (unitExpansion1 5 0) = true := by
  decide +kernel

theorem units1_cell_5_1 :
    agrees (unit 5 1) (shells 14 ((1:ℤ)-5)) (unitExpansion1 5 1) = true := by
  decide +kernel

theorem units1_cell_5_2 :
    agrees (unit 5 2) (shells 14 ((2:ℤ)-5)) (unitExpansion1 5 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
