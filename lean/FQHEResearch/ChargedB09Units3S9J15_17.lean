import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_9_15 :
    agrees (unit 9 15) (shells 14 ((15:ℤ)-9)) (unitExpansion3 9 15) = true := by
  decide +kernel

theorem units3_cell_9_16 :
    agrees (unit 9 16) (shells 14 ((16:ℤ)-9)) (unitExpansion3 9 16) = true := by
  decide +kernel

theorem units3_cell_9_17 :
    agrees (unit 9 17) (shells 14 ((17:ℤ)-9)) (unitExpansion3 9 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
