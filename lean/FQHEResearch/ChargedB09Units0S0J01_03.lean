import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_0_1 :
    agrees (unit 0 1) (shells 14 ((1:ℤ)-0)) (unitExpansion0 0 1) = true := by
  decide +kernel

theorem units0_cell_0_2 :
    agrees (unit 0 2) (shells 14 ((2:ℤ)-0)) (unitExpansion0 0 2) = true := by
  decide +kernel

theorem units0_cell_0_3 :
    agrees (unit 0 3) (shells 14 ((3:ℤ)-0)) (unitExpansion0 0 3) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
