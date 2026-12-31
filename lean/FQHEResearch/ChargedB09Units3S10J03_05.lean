import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_10_3 :
    agrees (unit 10 3) (shells 14 ((3:ℤ)-10)) (unitExpansion3 10 3) = true := by
  decide +kernel

theorem units3_cell_10_4 :
    agrees (unit 10 4) (shells 14 ((4:ℤ)-10)) (unitExpansion3 10 4) = true := by
  decide +kernel

theorem units3_cell_10_5 :
    agrees (unit 10 5) (shells 14 ((5:ℤ)-10)) (unitExpansion3 10 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
