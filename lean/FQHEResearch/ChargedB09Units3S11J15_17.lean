import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_11_15 :
    agrees (unit 11 15) (shells 14 ((15:ℤ)-11)) (unitExpansion3 11 15) = true := by
  decide +kernel

theorem units3_cell_11_16 :
    agrees (unit 11 16) (shells 14 ((16:ℤ)-11)) (unitExpansion3 11 16) = true := by
  decide +kernel

theorem units3_cell_11_17 :
    agrees (unit 11 17) (shells 14 ((17:ℤ)-11)) (unitExpansion3 11 17) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
