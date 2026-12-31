import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_7_9 :
    agrees (unit 7 9) (shells 14 ((9:ℤ)-7)) (unitExpansion2 7 9) = true := by
  decide +kernel

theorem units2_cell_7_10 :
    agrees (unit 7 10) (shells 14 ((10:ℤ)-7)) (unitExpansion2 7 10) = true := by
  decide +kernel

theorem units2_cell_7_11 :
    agrees (unit 7 11) (shells 14 ((11:ℤ)-7)) (unitExpansion2 7 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
