import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_10_0 :
    agrees (unit 10 0) (shells 14 ((0:ℤ)-10)) (unitExpansion3 10 0) = true := by
  decide +kernel

theorem units3_cell_10_1 :
    agrees (unit 10 1) (shells 14 ((1:ℤ)-10)) (unitExpansion3 10 1) = true := by
  decide +kernel

theorem units3_cell_10_2 :
    agrees (unit 10 2) (shells 14 ((2:ℤ)-10)) (unitExpansion3 10 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
