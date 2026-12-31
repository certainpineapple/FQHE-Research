import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_13_6 :
    agrees (unit 13 6) (shells 14 ((6:ℤ)-13)) (unitExpansion4 13 6) = true := by
  decide +kernel

theorem units4_cell_13_7 :
    agrees (unit 13 7) (shells 14 ((7:ℤ)-13)) (unitExpansion4 13 7) = true := by
  decide +kernel

theorem units4_cell_13_8 :
    agrees (unit 13 8) (shells 14 ((8:ℤ)-13)) (unitExpansion4 13 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
