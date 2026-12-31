import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_10_12 :
    agrees (unit 10 12) (shells 14 ((12:ℤ)-10)) (unitExpansion3 10 12) = true := by
  decide +kernel

theorem units3_cell_10_13 :
    agrees (unit 10 13) (shells 14 ((13:ℤ)-10)) (unitExpansion3 10 13) = true := by
  decide +kernel

theorem units3_cell_10_14 :
    agrees (unit 10 14) (shells 14 ((14:ℤ)-10)) (unitExpansion3 10 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
