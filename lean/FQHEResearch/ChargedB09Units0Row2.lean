import FQHEResearch.ChargedB09Units0S2J00_02
import FQHEResearch.ChargedB09Units0S2J03_05
import FQHEResearch.ChargedB09Units0S2J06_08
import FQHEResearch.ChargedB09Units0S2J09_11
import FQHEResearch.ChargedB09Units0S2J12_14
import FQHEResearch.ChargedB09Units0S2J15_17

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units0_row_2 : (List.range 18).all (fun j =>
    agrees (unit 2 j) (shells 14 ((j:ℤ)-2)) (unitExpansion0 2 j)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact units0_cell_2_0
  · exact units0_cell_2_1
  · exact units0_cell_2_2
  · exact units0_cell_2_3
  · exact units0_cell_2_4
  · exact units0_cell_2_5
  · exact units0_cell_2_6
  · exact units0_cell_2_7
  · exact units0_cell_2_8
  · exact units0_cell_2_9
  · exact units0_cell_2_10
  · exact units0_cell_2_11
  · exact units0_cell_2_12
  · exact units0_cell_2_13
  · exact units0_cell_2_14
  · exact units0_cell_2_15
  · exact units0_cell_2_16
  · exact units0_cell_2_17

end FQHEResearch.ChargedB09
