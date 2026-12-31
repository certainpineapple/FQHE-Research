import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_14_12 :
    agrees (unit 14 12) (shells 14 ((12:ℤ)-14)) (unitExpansion4 14 12) = true := by
  decide +kernel

theorem units4_cell_14_13 :
    agrees (unit 14 13) (shells 14 ((13:ℤ)-14)) (unitExpansion4 14 13) = true := by
  decide +kernel

theorem units4_cell_14_14 :
    agrees (unit 14 14) (shells 14 ((14:ℤ)-14)) (unitExpansion4 14 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
