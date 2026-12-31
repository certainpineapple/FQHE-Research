import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_4_15 :
    agrees (unit 4 15) (shells 14 ((15:ℤ)-4)) (unitExpansion1 4 15) = true := by
  decide +kernel

theorem units1_cell_4_16 :
    agrees (unit 4 16) (shells 14 ((16:ℤ)-4)) (unitExpansion1 4 16) = true := by
  decide +kernel

theorem units1_cell_4_17 :
    agrees (unit 4 17) (shells 14 ((17:ℤ)-4)) (unitExpansion1 4 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
