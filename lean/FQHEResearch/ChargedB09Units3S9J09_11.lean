import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_9_9 :
    agrees (unit 9 9) (shells 14 ((9:ℤ)-9)) (unitExpansion3 9 9) = true := by
  decide +kernel

theorem units3_cell_9_10 :
    agrees (unit 9 10) (shells 14 ((10:ℤ)-9)) (unitExpansion3 9 10) = true := by
  decide +kernel

theorem units3_cell_9_11 :
    agrees (unit 9 11) (shells 14 ((11:ℤ)-9)) (unitExpansion3 9 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
