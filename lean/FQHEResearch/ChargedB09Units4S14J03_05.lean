import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_14_3 :
    agrees (unit 14 3) (shells 14 ((3:ℤ)-14)) (unitExpansion4 14 3) = true := by
  decide +kernel

theorem units4_cell_14_4 :
    agrees (unit 14 4) (shells 14 ((4:ℤ)-14)) (unitExpansion4 14 4) = true := by
  decide +kernel

theorem units4_cell_14_5 :
    agrees (unit 14 5) (shells 14 ((5:ℤ)-14)) (unitExpansion4 14 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
