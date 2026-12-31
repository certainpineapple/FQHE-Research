import FQHEResearch.ChargedB09Units2S6J00_02
import FQHEResearch.ChargedB09Units2S6J03_05
import FQHEResearch.ChargedB09Units2S6J06_08
import FQHEResearch.ChargedB09Units2S6J09_11
import FQHEResearch.ChargedB09Units2S6J12_14
import FQHEResearch.ChargedB09Units2S6J15_17

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units2_row_6 : (List.range 18).all (fun j =>
    agrees (unit 6 j) (shells 14 ((j:ℤ)-6)) (unitExpansion2 6 j)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact units2_cell_6_0
  · exact units2_cell_6_1
  · exact units2_cell_6_2
  · exact units2_cell_6_3
  · exact units2_cell_6_4
  · exact units2_cell_6_5
  · exact units2_cell_6_6
  · exact units2_cell_6_7
  · exact units2_cell_6_8
  · exact units2_cell_6_9
  · exact units2_cell_6_10
  · exact units2_cell_6_11
  · exact units2_cell_6_12
  · exact units2_cell_6_13
  · exact units2_cell_6_14
  · exact units2_cell_6_15
  · exact units2_cell_6_16
  · exact units2_cell_6_17

end FQHEResearch.ChargedB09
