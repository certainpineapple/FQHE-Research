import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_6_6 :
    agrees (unit 6 6) (shells 14 ((6:ℤ)-6)) (unitExpansion2 6 6) = true := by
  decide +kernel

theorem units2_cell_6_7 :
    agrees (unit 6 7) (shells 14 ((7:ℤ)-6)) (unitExpansion2 6 7) = true := by
  decide +kernel

theorem units2_cell_6_8 :
    agrees (unit 6 8) (shells 14 ((8:ℤ)-6)) (unitExpansion2 6 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
