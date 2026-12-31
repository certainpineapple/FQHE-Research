import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_12_12 :
    agrees (unit 12 12) (shells 14 ((12:ℤ)-12)) (unitExpansion4 12 12) = true := by
  decide +kernel

theorem units4_cell_12_13 :
    agrees (unit 12 13) (shells 14 ((13:ℤ)-12)) (unitExpansion4 12 13) = true := by
  decide +kernel

theorem units4_cell_12_14 :
    agrees (unit 12 14) (shells 14 ((14:ℤ)-12)) (unitExpansion4 12 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
