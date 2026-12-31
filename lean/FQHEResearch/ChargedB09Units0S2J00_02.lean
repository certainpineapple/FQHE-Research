import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_2_0 :
    agrees (unit 2 0) (shells 14 ((0:ℤ)-2)) (unitExpansion0 2 0) = true := by
  decide +kernel

theorem units0_cell_2_1 :
    agrees (unit 2 1) (shells 14 ((1:ℤ)-2)) (unitExpansion0 2 1) = true := by
  decide +kernel

theorem units0_cell_2_2 :
    agrees (unit 2 2) (shells 14 ((2:ℤ)-2)) (unitExpansion0 2 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
