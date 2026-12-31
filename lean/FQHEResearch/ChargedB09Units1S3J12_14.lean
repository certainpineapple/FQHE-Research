import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_3_12 :
    agrees (unit 3 12) (shells 14 ((12:ℤ)-3)) (unitExpansion1 3 12) = true := by
  decide +kernel

theorem units1_cell_3_13 :
    agrees (unit 3 13) (shells 14 ((13:ℤ)-3)) (unitExpansion1 3 13) = true := by
  decide +kernel

theorem units1_cell_3_14 :
    agrees (unit 3 14) (shells 14 ((14:ℤ)-3)) (unitExpansion1 3 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
