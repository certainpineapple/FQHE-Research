import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_6_12 :
    agrees (unit 6 12) (shells 14 ((12:ℤ)-6)) (unitExpansion2 6 12) = true := by
  decide +kernel

theorem units2_cell_6_13 :
    agrees (unit 6 13) (shells 14 ((13:ℤ)-6)) (unitExpansion2 6 13) = true := by
  decide +kernel

theorem units2_cell_6_14 :
    agrees (unit 6 14) (shells 14 ((14:ℤ)-6)) (unitExpansion2 6 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
