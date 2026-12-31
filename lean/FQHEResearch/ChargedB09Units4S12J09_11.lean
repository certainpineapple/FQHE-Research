import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_12_9 :
    agrees (unit 12 9) (shells 14 ((9:ℤ)-12)) (unitExpansion4 12 9) = true := by
  decide +kernel

theorem units4_cell_12_10 :
    agrees (unit 12 10) (shells 14 ((10:ℤ)-12)) (unitExpansion4 12 10) = true := by
  decide +kernel

theorem units4_cell_12_11 :
    agrees (unit 12 11) (shells 14 ((11:ℤ)-12)) (unitExpansion4 12 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
