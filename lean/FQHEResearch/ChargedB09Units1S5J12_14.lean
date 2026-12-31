import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_5_12 :
    agrees (unit 5 12) (shells 14 ((12:ℤ)-5)) (unitExpansion1 5 12) = true := by
  decide +kernel

theorem units1_cell_5_13 :
    agrees (unit 5 13) (shells 14 ((13:ℤ)-5)) (unitExpansion1 5 13) = true := by
  decide +kernel

theorem units1_cell_5_14 :
    agrees (unit 5 14) (shells 14 ((14:ℤ)-5)) (unitExpansion1 5 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
