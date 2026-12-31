import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_2_3 :
    agrees (unit 2 3) (shells 14 ((3:ℤ)-2)) (unitExpansion0 2 3) = true := by
  decide +kernel

theorem units0_cell_2_4 :
    agrees (unit 2 4) (shells 14 ((4:ℤ)-2)) (unitExpansion0 2 4) = true := by
  decide +kernel

theorem units0_cell_2_5 :
    agrees (unit 2 5) (shells 14 ((5:ℤ)-2)) (unitExpansion0 2 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
