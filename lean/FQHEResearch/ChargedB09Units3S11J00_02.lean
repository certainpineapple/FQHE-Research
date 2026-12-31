import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_11_0 :
    agrees (unit 11 0) (shells 14 ((0:ℤ)-11)) (unitExpansion3 11 0) = true := by
  decide +kernel

theorem units3_cell_11_1 :
    agrees (unit 11 1) (shells 14 ((1:ℤ)-11)) (unitExpansion3 11 1) = true := by
  decide +kernel

theorem units3_cell_11_2 :
    agrees (unit 11 2) (shells 14 ((2:ℤ)-11)) (unitExpansion3 11 2) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
