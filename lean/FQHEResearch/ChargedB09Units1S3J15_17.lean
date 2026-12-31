import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_3_15 :
    agrees (unit 3 15) (shells 14 ((15:ℤ)-3)) (unitExpansion1 3 15) = true := by
  decide +kernel

theorem units1_cell_3_16 :
    agrees (unit 3 16) (shells 14 ((16:ℤ)-3)) (unitExpansion1 3 16) = true := by
  decide +kernel

theorem units1_cell_3_17 :
    agrees (unit 3 17) (shells 14 ((17:ℤ)-3)) (unitExpansion1 3 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
