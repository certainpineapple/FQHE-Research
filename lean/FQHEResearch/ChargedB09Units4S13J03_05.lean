import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_13_3 :
    agrees (unit 13 3) (shells 14 ((3:ℤ)-13)) (unitExpansion4 13 3) = true := by
  decide +kernel

theorem units4_cell_13_4 :
    agrees (unit 13 4) (shells 14 ((4:ℤ)-13)) (unitExpansion4 13 4) = true := by
  decide +kernel

theorem units4_cell_13_5 :
    agrees (unit 13 5) (shells 14 ((5:ℤ)-13)) (unitExpansion4 13 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
