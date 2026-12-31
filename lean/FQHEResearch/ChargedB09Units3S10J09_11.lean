import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_10_9 :
    agrees (unit 10 9) (shells 14 ((9:ℤ)-10)) (unitExpansion3 10 9) = true := by
  decide +kernel

theorem units3_cell_10_10 :
    agrees (unit 10 10) (shells 14 ((10:ℤ)-10)) (unitExpansion3 10 10) = true := by
  decide +kernel

theorem units3_cell_10_11 :
    agrees (unit 10 11) (shells 14 ((11:ℤ)-10)) (unitExpansion3 10 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
