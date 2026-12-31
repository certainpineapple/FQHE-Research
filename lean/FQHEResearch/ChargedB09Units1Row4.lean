import FQHEResearch.ChargedB09Units1S4J00_02
import FQHEResearch.ChargedB09Units1S4J03_05
import FQHEResearch.ChargedB09Units1S4J06_08
import FQHEResearch.ChargedB09Units1S4J09_11
import FQHEResearch.ChargedB09Units1S4J12_14
import FQHEResearch.ChargedB09Units1S4J15_17

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_row_4 : (List.range 18).all (fun j =>
    agrees (unit 4 j) (shells 14 ((j:ℤ)-4)) (unitExpansion1 4 j)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact units1_cell_4_0
  · exact units1_cell_4_1
  · exact units1_cell_4_2
  · exact units1_cell_4_3
  · exact units1_cell_4_4
  · exact units1_cell_4_5
  · exact units1_cell_4_6
  · exact units1_cell_4_7
  · exact units1_cell_4_8
  · exact units1_cell_4_9
  · exact units1_cell_4_10
  · exact units1_cell_4_11
  · exact units1_cell_4_12
  · exact units1_cell_4_13
  · exact units1_cell_4_14
  · exact units1_cell_4_15
  · exact units1_cell_4_16
  · exact units1_cell_4_17

end FQHEResearch.ChargedB09
