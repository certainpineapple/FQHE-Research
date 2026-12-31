import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_7_12 :
    agrees (unit 7 12) (shells 14 ((12:ℤ)-7)) (unitExpansion2 7 12) = true := by
  decide +kernel

theorem units2_cell_7_13 :
    agrees (unit 7 13) (shells 14 ((13:ℤ)-7)) (unitExpansion2 7 13) = true := by
  decide +kernel

theorem units2_cell_7_14 :
    agrees (unit 7 14) (shells 14 ((14:ℤ)-7)) (unitExpansion2 7 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
