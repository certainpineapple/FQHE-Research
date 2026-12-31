import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_12_3 :
    agrees (unit 12 3) (shells 14 ((3:ℤ)-12)) (unitExpansion4 12 3) = true := by
  decide +kernel

theorem units4_cell_12_4 :
    agrees (unit 12 4) (shells 14 ((4:ℤ)-12)) (unitExpansion4 12 4) = true := by
  decide +kernel

theorem units4_cell_12_5 :
    agrees (unit 12 5) (shells 14 ((5:ℤ)-12)) (unitExpansion4 12 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
