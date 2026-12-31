import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_8_3 :
    agrees (unit 8 3) (shells 14 ((3:ℤ)-8)) (unitExpansion2 8 3) = true := by
  decide +kernel

theorem units2_cell_8_4 :
    agrees (unit 8 4) (shells 14 ((4:ℤ)-8)) (unitExpansion2 8 4) = true := by
  decide +kernel

theorem units2_cell_8_5 :
    agrees (unit 8 5) (shells 14 ((5:ℤ)-8)) (unitExpansion2 8 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
