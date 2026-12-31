import FQHEResearch.ChargedB09Units4S13J00_02
import FQHEResearch.ChargedB09Units4S13J03_05
import FQHEResearch.ChargedB09Units4S13J06_08
import FQHEResearch.ChargedB09Units4S13J09_11
import FQHEResearch.ChargedB09Units4S13J12_14
import FQHEResearch.ChargedB09Units4S13J15_17

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_row_13 : (List.range 18).all (fun j =>
    agrees (unit 13 j) (shells 14 ((j:ℤ)-13)) (unitExpansion4 13 j)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact units4_cell_13_0
  · exact units4_cell_13_1
  · exact units4_cell_13_2
  · exact units4_cell_13_3
  · exact units4_cell_13_4
  · exact units4_cell_13_5
  · exact units4_cell_13_6
  · exact units4_cell_13_7
  · exact units4_cell_13_8
  · exact units4_cell_13_9
  · exact units4_cell_13_10
  · exact units4_cell_13_11
  · exact units4_cell_13_12
  · exact units4_cell_13_13
  · exact units4_cell_13_14
  · exact units4_cell_13_15
  · exact units4_cell_13_16
  · exact units4_cell_13_17

end FQHEResearch.ChargedB09
