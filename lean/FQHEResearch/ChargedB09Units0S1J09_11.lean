import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_1_9 :
    agrees (unit 1 9) (shells 14 ((9:ℤ)-1)) (unitExpansion0 1 9) = true := by
  decide +kernel

theorem units0_cell_1_10 :
    agrees (unit 1 10) (shells 14 ((10:ℤ)-1)) (unitExpansion0 1 10) = true := by
  decide +kernel

theorem units0_cell_1_11 :
    agrees (unit 1 11) (shells 14 ((11:ℤ)-1)) (unitExpansion0 1 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
