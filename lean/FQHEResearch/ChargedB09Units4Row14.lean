import FQHEResearch.ChargedB09Units4S14J00_02
import FQHEResearch.ChargedB09Units4S14J03_05
import FQHEResearch.ChargedB09Units4S14J06_08
import FQHEResearch.ChargedB09Units4S14J09_11
import FQHEResearch.ChargedB09Units4S14J12_14
import FQHEResearch.ChargedB09Units4S14J15_17

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units4_row_14 : (List.range 18).all (fun j =>
    agrees (unit 14 j) (shells 14 ((j:ℤ)-14)) (unitExpansion4 14 j)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact units4_cell_14_0
  · exact units4_cell_14_1
  · exact units4_cell_14_2
  · exact units4_cell_14_3
  · exact units4_cell_14_4
  · exact units4_cell_14_5
  · exact units4_cell_14_6
  · exact units4_cell_14_7
  · exact units4_cell_14_8
  · exact units4_cell_14_9
  · exact units4_cell_14_10
  · exact units4_cell_14_11
  · exact units4_cell_14_12
  · exact units4_cell_14_13
  · exact units4_cell_14_14
  · exact units4_cell_14_15
  · exact units4_cell_14_16
  · exact units4_cell_14_17

end FQHEResearch.ChargedB09
