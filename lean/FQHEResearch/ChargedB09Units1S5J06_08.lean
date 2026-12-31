import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_5_6 :
    agrees (unit 5 6) (shells 14 ((6:ℤ)-5)) (unitExpansion1 5 6) = true := by
  decide +kernel

theorem units1_cell_5_7 :
    agrees (unit 5 7) (shells 14 ((7:ℤ)-5)) (unitExpansion1 5 7) = true := by
  decide +kernel

theorem units1_cell_5_8 :
    agrees (unit 5 8) (shells 14 ((8:ℤ)-5)) (unitExpansion1 5 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
