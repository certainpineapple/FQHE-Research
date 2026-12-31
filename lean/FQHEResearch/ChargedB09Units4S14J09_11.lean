import FQHEResearch.ChargedB09Units4Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_cell_14_9 :
    agrees (unit 14 9) (shells 14 ((9:ℤ)-14)) (unitExpansion4 14 9) = true := by
  decide +kernel

theorem units4_cell_14_10 :
    agrees (unit 14 10) (shells 14 ((10:ℤ)-14)) (unitExpansion4 14 10) = true := by
  decide +kernel

theorem units4_cell_14_11 :
    agrees (unit 14 11) (shells 14 ((11:ℤ)-14)) (unitExpansion4 14 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
