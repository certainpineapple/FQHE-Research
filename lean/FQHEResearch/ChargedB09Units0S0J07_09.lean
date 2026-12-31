import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_0_7 :
    agrees (unit 0 7) (shells 14 ((7:ℤ)-0)) (unitExpansion0 0 7) = true := by
  decide +kernel

theorem units0_cell_0_8 :
    agrees (unit 0 8) (shells 14 ((8:ℤ)-0)) (unitExpansion0 0 8) = true := by
  decide +kernel

theorem units0_cell_0_9 :
    agrees (unit 0 9) (shells 14 ((9:ℤ)-0)) (unitExpansion0 0 9) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
