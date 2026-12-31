import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_8_9 :
    agrees (unit 8 9) (shells 14 ((9:ℤ)-8)) (unitExpansion2 8 9) = true := by
  decide +kernel

theorem units2_cell_8_10 :
    agrees (unit 8 10) (shells 14 ((10:ℤ)-8)) (unitExpansion2 8 10) = true := by
  decide +kernel

theorem units2_cell_8_11 :
    agrees (unit 8 11) (shells 14 ((11:ℤ)-8)) (unitExpansion2 8 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
