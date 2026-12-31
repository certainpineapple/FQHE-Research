import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_7_3 :
    agrees (unit 7 3) (shells 14 ((3:ℤ)-7)) (unitExpansion2 7 3) = true := by
  decide +kernel

theorem units2_cell_7_4 :
    agrees (unit 7 4) (shells 14 ((4:ℤ)-7)) (unitExpansion2 7 4) = true := by
  decide +kernel

theorem units2_cell_7_5 :
    agrees (unit 7 5) (shells 14 ((5:ℤ)-7)) (unitExpansion2 7 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
