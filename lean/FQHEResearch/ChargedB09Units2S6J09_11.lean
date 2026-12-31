import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_6_9 :
    agrees (unit 6 9) (shells 14 ((9:ℤ)-6)) (unitExpansion2 6 9) = true := by
  decide +kernel

theorem units2_cell_6_10 :
    agrees (unit 6 10) (shells 14 ((10:ℤ)-6)) (unitExpansion2 6 10) = true := by
  decide +kernel

theorem units2_cell_6_11 :
    agrees (unit 6 11) (shells 14 ((11:ℤ)-6)) (unitExpansion2 6 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
