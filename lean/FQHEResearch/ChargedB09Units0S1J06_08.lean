import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_1_6 :
    agrees (unit 1 6) (shells 14 ((6:ℤ)-1)) (unitExpansion0 1 6) = true := by
  decide +kernel

theorem units0_cell_1_7 :
    agrees (unit 1 7) (shells 14 ((7:ℤ)-1)) (unitExpansion0 1 7) = true := by
  decide +kernel

theorem units0_cell_1_8 :
    agrees (unit 1 8) (shells 14 ((8:ℤ)-1)) (unitExpansion0 1 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
