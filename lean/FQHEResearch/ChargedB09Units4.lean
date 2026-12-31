import FQHEResearch.ChargedB09Units4Row12
import FQHEResearch.ChargedB09Units4Row13
import FQHEResearch.ChargedB09Units4Row14

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units_checked4 : (List.range' 12 3).all (fun s => (List.range 18).all (fun j =>
    agrees (unit s j) (shells 14 ((j:ℤ)-s)) (unitExpansion4 s j))) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  have h := List.mem_range'.mp hs
  have he : s=12 ∨ s=13 ∨ s=14 := by omega
  rcases he with rfl|rfl|rfl
  · exact units4_row_12
  · exact units4_row_13
  · exact units4_row_14

end FQHEResearch.ChargedB09
