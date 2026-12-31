import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_4_6 :
    agrees (unit 4 6) (shells 14 ((6:ℤ)-4)) (unitExpansion1 4 6) = true := by
  decide +kernel

theorem units1_cell_4_7 :
    agrees (unit 4 7) (shells 14 ((7:ℤ)-4)) (unitExpansion1 4 7) = true := by
  decide +kernel

theorem units1_cell_4_8 :
    agrees (unit 4 8) (shells 14 ((8:ℤ)-4)) (unitExpansion1 4 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
