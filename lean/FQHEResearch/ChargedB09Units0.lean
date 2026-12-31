import FQHEResearch.ChargedB09Units0Row0
import FQHEResearch.ChargedB09Units0Row1
import FQHEResearch.ChargedB09Units0Row2

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units_checked0 : (List.range' 0 3).all (fun s => (List.range 18).all (fun j =>
    agrees (unit s j) (shells 14 ((j:ℤ)-s)) (unitExpansion0 s j))) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  have h := List.mem_range'.mp hs
  have he : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases he with rfl|rfl|rfl
  · exact units0_row_0
  · exact units0_row_1
  · exact units0_row_2

end FQHEResearch.ChargedB09
