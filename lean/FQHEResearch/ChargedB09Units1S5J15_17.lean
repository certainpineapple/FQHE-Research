import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_5_15 :
    agrees (unit 5 15) (shells 14 ((15:ℤ)-5)) (unitExpansion1 5 15) = true := by
  decide +kernel

theorem units1_cell_5_16 :
    agrees (unit 5 16) (shells 14 ((16:ℤ)-5)) (unitExpansion1 5 16) = true := by
  decide +kernel

theorem units1_cell_5_17 :
    agrees (unit 5 17) (shells 14 ((17:ℤ)-5)) (unitExpansion1 5 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
