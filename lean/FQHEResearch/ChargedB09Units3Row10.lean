import FQHEResearch.ChargedB09Units3S10J00_02
import FQHEResearch.ChargedB09Units3S10J03_05
import FQHEResearch.ChargedB09Units3S10J06_08
import FQHEResearch.ChargedB09Units3S10J09_11
import FQHEResearch.ChargedB09Units3S10J12_14
import FQHEResearch.ChargedB09Units3S10J15_17

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_row_10 : (List.range 18).all (fun j =>
    agrees (unit 10 j) (shells 14 ((j:ℤ)-10)) (unitExpansion3 10 j)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact units3_cell_10_0
  · exact units3_cell_10_1
  · exact units3_cell_10_2
  · exact units3_cell_10_3
  · exact units3_cell_10_4
  · exact units3_cell_10_5
  · exact units3_cell_10_6
  · exact units3_cell_10_7
  · exact units3_cell_10_8
  · exact units3_cell_10_9
  · exact units3_cell_10_10
  · exact units3_cell_10_11
  · exact units3_cell_10_12
  · exact units3_cell_10_13
  · exact units3_cell_10_14
  · exact units3_cell_10_15
  · exact units3_cell_10_16
  · exact units3_cell_10_17

end FQHEResearch.ChargedB09
