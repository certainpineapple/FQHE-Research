import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_11_6 :
    agrees (unit 11 6) (shells 14 ((6:ℤ)-11)) (unitExpansion3 11 6) = true := by
  decide +kernel

theorem units3_cell_11_7 :
    agrees (unit 11 7) (shells 14 ((7:ℤ)-11)) (unitExpansion3 11 7) = true := by
  decide +kernel

theorem units3_cell_11_8 :
    agrees (unit 11 8) (shells 14 ((8:ℤ)-11)) (unitExpansion3 11 8) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
