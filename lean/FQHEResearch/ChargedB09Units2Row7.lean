import FQHEResearch.ChargedB09Units2S7J00_02
import FQHEResearch.ChargedB09Units2S7J03_05
import FQHEResearch.ChargedB09Units2S7J06_08
import FQHEResearch.ChargedB09Units2S7J09_11
import FQHEResearch.ChargedB09Units2S7J12_14
import FQHEResearch.ChargedB09Units2S7J15_17

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_row_7 : (List.range 18).all (fun j =>
    agrees (unit 7 j) (shells 14 ((j:ℤ)-7)) (unitExpansion2 7 j)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact units2_cell_7_0
  · exact units2_cell_7_1
  · exact units2_cell_7_2
  · exact units2_cell_7_3
  · exact units2_cell_7_4
  · exact units2_cell_7_5
  · exact units2_cell_7_6
  · exact units2_cell_7_7
  · exact units2_cell_7_8
  · exact units2_cell_7_9
  · exact units2_cell_7_10
  · exact units2_cell_7_11
  · exact units2_cell_7_12
  · exact units2_cell_7_13
  · exact units2_cell_7_14
  · exact units2_cell_7_15
  · exact units2_cell_7_16
  · exact units2_cell_7_17

end FQHEResearch.ChargedB09
