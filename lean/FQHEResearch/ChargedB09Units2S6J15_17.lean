import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_6_15 :
    agrees (unit 6 15) (shells 14 ((15:ℤ)-6)) (unitExpansion2 6 15) = true := by
  decide +kernel

theorem units2_cell_6_16 :
    agrees (unit 6 16) (shells 14 ((16:ℤ)-6)) (unitExpansion2 6 16) = true := by
  decide +kernel

theorem units2_cell_6_17 :
    agrees (unit 6 17) (shells 14 ((17:ℤ)-6)) (unitExpansion2 6 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
