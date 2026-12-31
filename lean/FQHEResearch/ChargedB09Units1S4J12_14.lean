import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_4_12 :
    agrees (unit 4 12) (shells 14 ((12:ℤ)-4)) (unitExpansion1 4 12) = true := by
  decide +kernel

theorem units1_cell_4_13 :
    agrees (unit 4 13) (shells 14 ((13:ℤ)-4)) (unitExpansion1 4 13) = true := by
  decide +kernel

theorem units1_cell_4_14 :
    agrees (unit 4 14) (shells 14 ((14:ℤ)-4)) (unitExpansion1 4 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
