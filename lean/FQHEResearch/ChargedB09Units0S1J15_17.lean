import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_1_15 :
    agrees (unit 1 15) (shells 14 ((15:ℤ)-1)) (unitExpansion0 1 15) = true := by
  decide +kernel

theorem units0_cell_1_16 :
    agrees (unit 1 16) (shells 14 ((16:ℤ)-1)) (unitExpansion0 1 16) = true := by
  decide +kernel

theorem units0_cell_1_17 :
    agrees (unit 1 17) (shells 14 ((17:ℤ)-1)) (unitExpansion0 1 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
