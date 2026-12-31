import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_14_6 :
    agrees (unit 14 6) (shells 14 ((6:ℤ)-14)) (unitExpansion4 14 6) = true := by
  decide +kernel

theorem units4_cell_14_7 :
    agrees (unit 14 7) (shells 14 ((7:ℤ)-14)) (unitExpansion4 14 7) = true := by
  decide +kernel

theorem units4_cell_14_8 :
    agrees (unit 14 8) (shells 14 ((8:ℤ)-14)) (unitExpansion4 14 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
