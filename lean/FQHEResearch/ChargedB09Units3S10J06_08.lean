import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_10_6 :
    agrees (unit 10 6) (shells 14 ((6:ℤ)-10)) (unitExpansion3 10 6) = true := by
  decide +kernel

theorem units3_cell_10_7 :
    agrees (unit 10 7) (shells 14 ((7:ℤ)-10)) (unitExpansion3 10 7) = true := by
  decide +kernel

theorem units3_cell_10_8 :
    agrees (unit 10 8) (shells 14 ((8:ℤ)-10)) (unitExpansion3 10 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
