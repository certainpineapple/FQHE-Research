import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_0_10 :
    agrees (unit 0 10) (shells 14 ((10:ℤ)-0)) (unitExpansion0 0 10) = true := by
  decide +kernel

theorem units0_cell_0_11 :
    agrees (unit 0 11) (shells 14 ((11:ℤ)-0)) (unitExpansion0 0 11) = true := by
  decide +kernel

theorem units0_cell_0_12 :
    agrees (unit 0 12) (shells 14 ((12:ℤ)-0)) (unitExpansion0 0 12) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
