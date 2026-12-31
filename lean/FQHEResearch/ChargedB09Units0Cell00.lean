import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_0_0 :
    agrees (unit 0 0) (shells 14 ((0:ℤ)-0)) (unitExpansion0 0 0) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
