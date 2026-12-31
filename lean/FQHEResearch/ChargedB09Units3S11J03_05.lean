import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_11_3 :
    agrees (unit 11 3) (shells 14 ((3:ℤ)-11)) (unitExpansion3 11 3) = true := by
  decide +kernel

theorem units3_cell_11_4 :
    agrees (unit 11 4) (shells 14 ((4:ℤ)-11)) (unitExpansion3 11 4) = true := by
  decide +kernel

theorem units3_cell_11_5 :
    agrees (unit 11 5) (shells 14 ((5:ℤ)-11)) (unitExpansion3 11 5) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
