import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_8_6 :
    agrees (unit 8 6) (shells 14 ((6:ℤ)-8)) (unitExpansion2 8 6) = true := by
  decide +kernel

theorem units2_cell_8_7 :
    agrees (unit 8 7) (shells 14 ((7:ℤ)-8)) (unitExpansion2 8 7) = true := by
  decide +kernel

theorem units2_cell_8_8 :
    agrees (unit 8 8) (shells 14 ((8:ℤ)-8)) (unitExpansion2 8 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
