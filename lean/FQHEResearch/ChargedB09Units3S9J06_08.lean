import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_9_6 :
    agrees (unit 9 6) (shells 14 ((6:ℤ)-9)) (unitExpansion3 9 6) = true := by
  decide +kernel

theorem units3_cell_9_7 :
    agrees (unit 9 7) (shells 14 ((7:ℤ)-9)) (unitExpansion3 9 7) = true := by
  decide +kernel

theorem units3_cell_9_8 :
    agrees (unit 9 8) (shells 14 ((8:ℤ)-9)) (unitExpansion3 9 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
