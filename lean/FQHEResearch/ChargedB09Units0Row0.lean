import FQHEResearch.ChargedB09Units0Cell00
import FQHEResearch.ChargedB09Units0S0J01_03
import FQHEResearch.ChargedB09Units0S0J04_06
import FQHEResearch.ChargedB09Units0S0J07_09
import FQHEResearch.ChargedB09Units0S0J10_12
import FQHEResearch.ChargedB09Units0S0J13_15
import FQHEResearch.ChargedB09Units0S0J16_17

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_row_0 : (List.range 18).all (fun j =>
    agrees (unit 0 j) (shells 14 ((j:ℤ)-0)) (unitExpansion0 0 j)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact units0_cell_0_0
  · exact units0_cell_0_1
  · exact units0_cell_0_2
  · exact units0_cell_0_3
  · exact units0_cell_0_4
  · exact units0_cell_0_5
  · exact units0_cell_0_6
  · exact units0_cell_0_7
  · exact units0_cell_0_8
  · exact units0_cell_0_9
  · exact units0_cell_0_10
  · exact units0_cell_0_11
  · exact units0_cell_0_12
  · exact units0_cell_0_13
  · exact units0_cell_0_14
  · exact units0_cell_0_15
  · exact units0_cell_0_16
  · exact units0_cell_0_17

end FQHEResearch.ChargedB09
