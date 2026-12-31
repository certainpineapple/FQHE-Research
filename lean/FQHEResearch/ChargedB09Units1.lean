import FQHEResearch.ChargedB09Units1Row3
import FQHEResearch.ChargedB09Units1Row4
import FQHEResearch.ChargedB09Units1Row5

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units_checked1 : (List.range' 3 3).all (fun s => (List.range 18).all (fun j =>
    agrees (unit s j) (shells 14 ((j:ℤ)-s)) (unitExpansion1 s j))) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  have h := List.mem_range'.mp hs
  have he : s=3 ∨ s=4 ∨ s=5 := by omega
  rcases he with rfl|rfl|rfl
  · exact units1_row_3
  · exact units1_row_4
  · exact units1_row_5

end FQHEResearch.ChargedB09
