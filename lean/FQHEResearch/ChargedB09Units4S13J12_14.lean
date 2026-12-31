import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_13_12 :
    agrees (unit 13 12) (shells 14 ((12:ℤ)-13)) (unitExpansion4 13 12) = true := by
  decide +kernel

theorem units4_cell_13_13 :
    agrees (unit 13 13) (shells 14 ((13:ℤ)-13)) (unitExpansion4 13 13) = true := by
  decide +kernel

theorem units4_cell_13_14 :
    agrees (unit 13 14) (shells 14 ((14:ℤ)-13)) (unitExpansion4 13 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
