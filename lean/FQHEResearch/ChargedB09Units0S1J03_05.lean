import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_1_3 :
    agrees (unit 1 3) (shells 14 ((3:ℤ)-1)) (unitExpansion0 1 3) = true := by
  decide +kernel

theorem units0_cell_1_4 :
    agrees (unit 1 4) (shells 14 ((4:ℤ)-1)) (unitExpansion0 1 4) = true := by
  decide +kernel

theorem units0_cell_1_5 :
    agrees (unit 1 5) (shells 14 ((5:ℤ)-1)) (unitExpansion0 1 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
