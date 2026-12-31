import FQHEResearch.ChargedB09Units3Data

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_cell_11_9 :
    agrees (unit 11 9) (shells 14 ((9:ℤ)-11)) (unitExpansion3 11 9) = true := by
  decide +kernel

theorem units3_cell_11_10 :
    agrees (unit 11 10) (shells 14 ((10:ℤ)-11)) (unitExpansion3 11 10) = true := by
  decide +kernel

theorem units3_cell_11_11 :
    agrees (unit 11 11) (shells 14 ((11:ℤ)-11)) (unitExpansion3 11 11) = true := by
  decide +kernel

end FQHEResearch.ChargedB09
