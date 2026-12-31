import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_4_3 :
    agrees (unit 4 3) (shells 14 ((3:ℤ)-4)) (unitExpansion1 4 3) = true := by
  decide +kernel

theorem units1_cell_4_4 :
    agrees (unit 4 4) (shells 14 ((4:ℤ)-4)) (unitExpansion1 4 4) = true := by
  decide +kernel

theorem units1_cell_4_5 :
    agrees (unit 4 5) (shells 14 ((5:ℤ)-4)) (unitExpansion1 4 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
