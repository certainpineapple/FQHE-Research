import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_3_6 :
    agrees (unit 3 6) (shells 14 ((6:ℤ)-3)) (unitExpansion1 3 6) = true := by
  decide +kernel

theorem units1_cell_3_7 :
    agrees (unit 3 7) (shells 14 ((7:ℤ)-3)) (unitExpansion1 3 7) = true := by
  decide +kernel

theorem units1_cell_3_8 :
    agrees (unit 3 8) (shells 14 ((8:ℤ)-3)) (unitExpansion1 3 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
