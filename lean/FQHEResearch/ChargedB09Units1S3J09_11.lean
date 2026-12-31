import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_3_9 :
    agrees (unit 3 9) (shells 14 ((9:ℤ)-3)) (unitExpansion1 3 9) = true := by
  decide +kernel

theorem units1_cell_3_10 :
    agrees (unit 3 10) (shells 14 ((10:ℤ)-3)) (unitExpansion1 3 10) = true := by
  decide +kernel

theorem units1_cell_3_11 :
    agrees (unit 3 11) (shells 14 ((11:ℤ)-3)) (unitExpansion1 3 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
