import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_3_3 :
    agrees (unit 3 3) (shells 14 ((3:ℤ)-3)) (unitExpansion1 3 3) = true := by
  decide +kernel

theorem units1_cell_3_4 :
    agrees (unit 3 4) (shells 14 ((4:ℤ)-3)) (unitExpansion1 3 4) = true := by
  decide +kernel

theorem units1_cell_3_5 :
    agrees (unit 3 5) (shells 14 ((5:ℤ)-3)) (unitExpansion1 3 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
