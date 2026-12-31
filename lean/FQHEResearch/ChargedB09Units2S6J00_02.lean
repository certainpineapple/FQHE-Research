import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_6_0 :
    agrees (unit 6 0) (shells 14 ((0:ℤ)-6)) (unitExpansion2 6 0) = true := by
  decide +kernel

theorem units2_cell_6_1 :
    agrees (unit 6 1) (shells 14 ((1:ℤ)-6)) (unitExpansion2 6 1) = true := by
  decide +kernel

theorem units2_cell_6_2 :
    agrees (unit 6 2) (shells 14 ((2:ℤ)-6)) (unitExpansion2 6 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
