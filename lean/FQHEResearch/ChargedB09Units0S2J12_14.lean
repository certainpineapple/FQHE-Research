import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_2_12 :
    agrees (unit 2 12) (shells 14 ((12:ℤ)-2)) (unitExpansion0 2 12) = true := by
  decide +kernel

theorem units0_cell_2_13 :
    agrees (unit 2 13) (shells 14 ((13:ℤ)-2)) (unitExpansion0 2 13) = true := by
  decide +kernel

theorem units0_cell_2_14 :
    agrees (unit 2 14) (shells 14 ((14:ℤ)-2)) (unitExpansion0 2 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
