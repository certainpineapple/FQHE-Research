import FQHEResearch.ChargedB09Units0Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_cell_0_4 :
    agrees (unit 0 4) (shells 14 ((4:ℤ)-0)) (unitExpansion0 0 4) = true := by
  decide +kernel

theorem units0_cell_0_5 :
    agrees (unit 0 5) (shells 14 ((5:ℤ)-0)) (unitExpansion0 0 5) = true := by
  decide +kernel

theorem units0_cell_0_6 :
    agrees (unit 0 6) (shells 14 ((6:ℤ)-0)) (unitExpansion0 0 6) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
