import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_8_0 :
    agrees (unit 8 0) (shells 14 ((0:ℤ)-8)) (unitExpansion2 8 0) = true := by
  decide +kernel

theorem units2_cell_8_1 :
    agrees (unit 8 1) (shells 14 ((1:ℤ)-8)) (unitExpansion2 8 1) = true := by
  decide +kernel

theorem units2_cell_8_2 :
    agrees (unit 8 2) (shells 14 ((2:ℤ)-8)) (unitExpansion2 8 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
