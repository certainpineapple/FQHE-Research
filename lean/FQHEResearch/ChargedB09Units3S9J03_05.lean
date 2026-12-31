import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_9_3 :
    agrees (unit 9 3) (shells 14 ((3:ℤ)-9)) (unitExpansion3 9 3) = true := by
  decide +kernel

theorem units3_cell_9_4 :
    agrees (unit 9 4) (shells 14 ((4:ℤ)-9)) (unitExpansion3 9 4) = true := by
  decide +kernel

theorem units3_cell_9_5 :
    agrees (unit 9 5) (shells 14 ((5:ℤ)-9)) (unitExpansion3 9 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
