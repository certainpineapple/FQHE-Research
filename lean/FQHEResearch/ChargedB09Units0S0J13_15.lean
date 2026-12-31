import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_0_13 :
    agrees (unit 0 13) (shells 14 ((13:ℤ)-0)) (unitExpansion0 0 13) = true := by
  decide +kernel

theorem units0_cell_0_14 :
    agrees (unit 0 14) (shells 14 ((14:ℤ)-0)) (unitExpansion0 0 14) = true := by
  decide +kernel

theorem units0_cell_0_15 :
    agrees (unit 0 15) (shells 14 ((15:ℤ)-0)) (unitExpansion0 0 15) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
