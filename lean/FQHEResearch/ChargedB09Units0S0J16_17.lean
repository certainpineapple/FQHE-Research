import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_0_16 :
    agrees (unit 0 16) (shells 14 ((16:ℤ)-0)) (unitExpansion0 0 16) = true := by
  decide +kernel

theorem units0_cell_0_17 :
    agrees (unit 0 17) (shells 14 ((17:ℤ)-0)) (unitExpansion0 0 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
