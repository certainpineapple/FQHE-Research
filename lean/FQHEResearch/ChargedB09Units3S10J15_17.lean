import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_10_15 :
    agrees (unit 10 15) (shells 14 ((15:ℤ)-10)) (unitExpansion3 10 15) = true := by
  decide +kernel

theorem units3_cell_10_16 :
    agrees (unit 10 16) (shells 14 ((16:ℤ)-10)) (unitExpansion3 10 16) = true := by
  decide +kernel

theorem units3_cell_10_17 :
    agrees (unit 10 17) (shells 14 ((17:ℤ)-10)) (unitExpansion3 10 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
