import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_12_6 :
    agrees (unit 12 6) (shells 14 ((6:ℤ)-12)) (unitExpansion4 12 6) = true := by
  decide +kernel

theorem units4_cell_12_7 :
    agrees (unit 12 7) (shells 14 ((7:ℤ)-12)) (unitExpansion4 12 7) = true := by
  decide +kernel

theorem units4_cell_12_8 :
    agrees (unit 12 8) (shells 14 ((8:ℤ)-12)) (unitExpansion4 12 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
