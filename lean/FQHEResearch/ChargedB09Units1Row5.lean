import FQHEResearch.ChargedB09Units1S5J00_02
import FQHEResearch.ChargedB09Units1S5J03_05
import FQHEResearch.ChargedB09Units1S5J06_08
import FQHEResearch.ChargedB09Units1S5J09_11
import FQHEResearch.ChargedB09Units1S5J12_14
import FQHEResearch.ChargedB09Units1S5J15_17

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units1_row_5 : (List.range 18).all (fun j =>
    agrees (unit 5 j) (shells 14 ((j:ℤ)-5)) (unitExpansion1 5 j)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact units1_cell_5_0
  · exact units1_cell_5_1
  · exact units1_cell_5_2
  · exact units1_cell_5_3
  · exact units1_cell_5_4
  · exact units1_cell_5_5
  · exact units1_cell_5_6
  · exact units1_cell_5_7
  · exact units1_cell_5_8
  · exact units1_cell_5_9
  · exact units1_cell_5_10
  · exact units1_cell_5_11
  · exact units1_cell_5_12
  · exact units1_cell_5_13
  · exact units1_cell_5_14
  · exact units1_cell_5_15
  · exact units1_cell_5_16
  · exact units1_cell_5_17

end FQHEResearch.ChargedB09
