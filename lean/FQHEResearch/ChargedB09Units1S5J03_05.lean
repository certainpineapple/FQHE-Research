import FQHEResearch.ChargedB09Units1Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_cell_5_3 :
    agrees (unit 5 3) (shells 14 ((3:ℤ)-5)) (unitExpansion1 5 3) = true := by
  decide +kernel

theorem units1_cell_5_4 :
    agrees (unit 5 4) (shells 14 ((4:ℤ)-5)) (unitExpansion1 5 4) = true := by
  decide +kernel

theorem units1_cell_5_5 :
    agrees (unit 5 5) (shells 14 ((5:ℤ)-5)) (unitExpansion1 5 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
