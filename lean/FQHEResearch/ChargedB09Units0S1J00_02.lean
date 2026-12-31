import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_1_0 :
    agrees (unit 1 0) (shells 14 ((0:ℤ)-1)) (unitExpansion0 1 0) = true := by
  decide +kernel

theorem units0_cell_1_1 :
    agrees (unit 1 1) (shells 14 ((1:ℤ)-1)) (unitExpansion0 1 1) = true := by
  decide +kernel

theorem units0_cell_1_2 :
    agrees (unit 1 2) (shells 14 ((2:ℤ)-1)) (unitExpansion0 1 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
