import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_8_15 :
    agrees (unit 8 15) (shells 14 ((15:ℤ)-8)) (unitExpansion2 8 15) = true := by
  decide +kernel

theorem units2_cell_8_16 :
    agrees (unit 8 16) (shells 14 ((16:ℤ)-8)) (unitExpansion2 8 16) = true := by
  decide +kernel

theorem units2_cell_8_17 :
    agrees (unit 8 17) (shells 14 ((17:ℤ)-8)) (unitExpansion2 8 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
