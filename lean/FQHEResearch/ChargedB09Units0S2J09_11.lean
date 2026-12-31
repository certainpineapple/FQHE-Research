import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_2_9 :
    agrees (unit 2 9) (shells 14 ((9:ℤ)-2)) (unitExpansion0 2 9) = true := by
  decide +kernel

theorem units0_cell_2_10 :
    agrees (unit 2 10) (shells 14 ((10:ℤ)-2)) (unitExpansion0 2 10) = true := by
  decide +kernel

theorem units0_cell_2_11 :
    agrees (unit 2 11) (shells 14 ((11:ℤ)-2)) (unitExpansion0 2 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
