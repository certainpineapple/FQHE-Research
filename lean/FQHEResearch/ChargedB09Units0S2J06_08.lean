import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_2_6 :
    agrees (unit 2 6) (shells 14 ((6:ℤ)-2)) (unitExpansion0 2 6) = true := by
  decide +kernel

theorem units0_cell_2_7 :
    agrees (unit 2 7) (shells 14 ((7:ℤ)-2)) (unitExpansion0 2 7) = true := by
  decide +kernel

theorem units0_cell_2_8 :
    agrees (unit 2 8) (shells 14 ((8:ℤ)-2)) (unitExpansion0 2 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
