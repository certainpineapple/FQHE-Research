import FQHEResearch.ChargedB09Units3Row9
import FQHEResearch.ChargedB09Units3Row10
import FQHEResearch.ChargedB09Units3Row11

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units_checked3 : (List.range' 9 3).all (fun s => (List.range 18).all (fun j =>
    agrees (unit s j) (shells 14 ((j:ℤ)-s)) (unitExpansion3 s j))) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  have h := List.mem_range'.mp hs
  have he : s=9 ∨ s=10 ∨ s=11 := by omega
  rcases he with rfl|rfl|rfl
  · exact units3_row_9
  · exact units3_row_10
  · exact units3_row_11

end FQHEResearch.ChargedB09
