import FQHEResearch.ChargedB09Units2Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_cell_6_3 :
    agrees (unit 6 3) (shells 14 ((3:ℤ)-6)) (unitExpansion2 6 3) = true := by
  decide +kernel

theorem units2_cell_6_4 :
    agrees (unit 6 4) (shells 14 ((4:ℤ)-6)) (unitExpansion2 6 4) = true := by
  decide +kernel

theorem units2_cell_6_5 :
    agrees (unit 6 5) (shells 14 ((5:ℤ)-6)) (unitExpansion2 6 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
