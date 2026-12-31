import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_7_0 :
    agrees (unit 7 0) (shells 14 ((0:ℤ)-7)) (unitExpansion2 7 0) = true := by
  decide +kernel

theorem units2_cell_7_1 :
    agrees (unit 7 1) (shells 14 ((1:ℤ)-7)) (unitExpansion2 7 1) = true := by
  decide +kernel

theorem units2_cell_7_2 :
    agrees (unit 7 2) (shells 14 ((2:ℤ)-7)) (unitExpansion2 7 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
