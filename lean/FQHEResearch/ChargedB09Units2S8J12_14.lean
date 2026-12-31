import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_8_12 :
    agrees (unit 8 12) (shells 14 ((12:ℤ)-8)) (unitExpansion2 8 12) = true := by
  decide +kernel

theorem units2_cell_8_13 :
    agrees (unit 8 13) (shells 14 ((13:ℤ)-8)) (unitExpansion2 8 13) = true := by
  decide +kernel

theorem units2_cell_8_14 :
    agrees (unit 8 14) (shells 14 ((14:ℤ)-8)) (unitExpansion2 8 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
