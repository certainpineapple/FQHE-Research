import FQHEResearch.ChargedB09Units2Row6
import FQHEResearch.ChargedB09Units2Row7
import FQHEResearch.ChargedB09Units2Row8

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem units_checked2 : (List.range' 6 3).all (fun s => (List.range 18).all (fun j =>
    agrees (unit s j) (shells 14 ((j:ℤ)-s)) (unitExpansion2 s j))) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  have h := List.mem_range'.mp hs
  have he : s=6 ∨ s=7 ∨ s=8 := by omega
  rcases he with rfl|rfl|rfl
  · exact units2_row_6
  · exact units2_row_7
  · exact units2_row_8

end FQHEResearch.ChargedB09
