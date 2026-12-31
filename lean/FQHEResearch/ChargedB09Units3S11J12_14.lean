import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_11_12 :
    agrees (unit 11 12) (shells 14 ((12:ℤ)-11)) (unitExpansion3 11 12) = true := by
  decide +kernel

theorem units3_cell_11_13 :
    agrees (unit 11 13) (shells 14 ((13:ℤ)-11)) (unitExpansion3 11 13) = true := by
  decide +kernel

theorem units3_cell_11_14 :
    agrees (unit 11 14) (shells 14 ((14:ℤ)-11)) (unitExpansion3 11 14) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
