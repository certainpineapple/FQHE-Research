import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_7_15 :
    agrees (unit 7 15) (shells 14 ((15:ℤ)-7)) (unitExpansion2 7 15) = true := by
  decide +kernel

theorem units2_cell_7_16 :
    agrees (unit 7 16) (shells 14 ((16:ℤ)-7)) (unitExpansion2 7 16) = true := by
  decide +kernel

theorem units2_cell_7_17 :
    agrees (unit 7 17) (shells 14 ((17:ℤ)-7)) (unitExpansion2 7 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
