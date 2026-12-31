import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_1_12 :
    agrees (unit 1 12) (shells 14 ((12:ℤ)-1)) (unitExpansion0 1 12) = true := by
  decide +kernel

theorem units0_cell_1_13 :
    agrees (unit 1 13) (shells 14 ((13:ℤ)-1)) (unitExpansion0 1 13) = true := by
  decide +kernel

theorem units0_cell_1_14 :
    agrees (unit 1 14) (shells 14 ((14:ℤ)-1)) (unitExpansion0 1 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
