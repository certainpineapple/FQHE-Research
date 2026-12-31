import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_9_0 :
    agrees (unit 9 0) (shells 14 ((0:ℤ)-9)) (unitExpansion3 9 0) = true := by
  decide +kernel

theorem units3_cell_9_1 :
    agrees (unit 9 1) (shells 14 ((1:ℤ)-9)) (unitExpansion3 9 1) = true := by
  decide +kernel

theorem units3_cell_9_2 :
    agrees (unit 9 2) (shells 14 ((2:ℤ)-9)) (unitExpansion3 9 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
