import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_9_12 :
    agrees (unit 9 12) (shells 14 ((12:ℤ)-9)) (unitExpansion3 9 12) = true := by
  decide +kernel

theorem units3_cell_9_13 :
    agrees (unit 9 13) (shells 14 ((13:ℤ)-9)) (unitExpansion3 9 13) = true := by
  decide +kernel

theorem units3_cell_9_14 :
    agrees (unit 9 14) (shells 14 ((14:ℤ)-9)) (unitExpansion3 9 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
