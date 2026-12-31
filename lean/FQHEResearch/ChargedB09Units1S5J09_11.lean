import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_5_9 :
    agrees (unit 5 9) (shells 14 ((9:ℤ)-5)) (unitExpansion1 5 9) = true := by
  decide +kernel

theorem units1_cell_5_10 :
    agrees (unit 5 10) (shells 14 ((10:ℤ)-5)) (unitExpansion1 5 10) = true := by
  decide +kernel

theorem units1_cell_5_11 :
    agrees (unit 5 11) (shells 14 ((11:ℤ)-5)) (unitExpansion1 5 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
