import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_4_9 :
    agrees (unit 4 9) (shells 14 ((9:ℤ)-4)) (unitExpansion1 4 9) = true := by
  decide +kernel

theorem units1_cell_4_10 :
    agrees (unit 4 10) (shells 14 ((10:ℤ)-4)) (unitExpansion1 4 10) = true := by
  decide +kernel

theorem units1_cell_4_11 :
    agrees (unit 4 11) (shells 14 ((11:ℤ)-4)) (unitExpansion1 4 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
