import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_2_15 :
    agrees (unit 2 15) (shells 14 ((15:ℤ)-2)) (unitExpansion0 2 15) = true := by
  decide +kernel

theorem units0_cell_2_16 :
    agrees (unit 2 16) (shells 14 ((16:ℤ)-2)) (unitExpansion0 2 16) = true := by
  decide +kernel

theorem units0_cell_2_17 :
    agrees (unit 2 17) (shells 14 ((17:ℤ)-2)) (unitExpansion0 2 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
