import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_7_6 :
    agrees (unit 7 6) (shells 14 ((6:ℤ)-7)) (unitExpansion2 7 6) = true := by
  decide +kernel

theorem units2_cell_7_7 :
    agrees (unit 7 7) (shells 14 ((7:ℤ)-7)) (unitExpansion2 7 7) = true := by
  decide +kernel

theorem units2_cell_7_8 :
    agrees (unit 7 8) (shells 14 ((8:ℤ)-7)) (unitExpansion2 7 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
