import FQHEResearch.ChargedB09Units3S11J00_02
import FQHEResearch.ChargedB09Units3S11J03_05
import FQHEResearch.ChargedB09Units3S11J06_08
import FQHEResearch.ChargedB09Units3S11J09_11
import FQHEResearch.ChargedB09Units3S11J12_14
import FQHEResearch.ChargedB09Units3S11J15_17

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units3_row_11 : (List.range 18).all (fun j =>
    agrees (unit 11 j) (shells 14 ((j:ℤ)-11)) (unitExpansion3 11 j)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact units3_cell_11_0
  · exact units3_cell_11_1
  · exact units3_cell_11_2
  · exact units3_cell_11_3
  · exact units3_cell_11_4
  · exact units3_cell_11_5
  · exact units3_cell_11_6
  · exact units3_cell_11_7
  · exact units3_cell_11_8
  · exact units3_cell_11_9
  · exact units3_cell_11_10
  · exact units3_cell_11_11
  · exact units3_cell_11_12
  · exact units3_cell_11_13
  · exact units3_cell_11_14
  · exact units3_cell_11_15
  · exact units3_cell_11_16
  · exact units3_cell_11_17

end FQHEResearch.ChargedB09
