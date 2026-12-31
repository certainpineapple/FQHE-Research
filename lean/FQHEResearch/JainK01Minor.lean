import FQHEResearch.JainK01Entries

/-! Each matrix element is computed from the ordinary (unprojected)
differential rows using integer arithmetic checked by the kernel. -/

namespace FQHEResearch.JainK01Minor
open FQHEResearch.JainK01Sample FQHEResearch.JainK01Entries

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem row0 (j : Fin 8) : sample 0 j.val = values 0 j.val := by
  fin_cases j <;> decide +kernel

theorem row1 (j : Fin 8) : sample 1 j.val = values 1 j.val := by
  fin_cases j <;> decide +kernel

theorem row2 (j : Fin 8) : sample 2 j.val = values 2 j.val := by
  fin_cases j <;> decide +kernel

theorem row3 (j : Fin 8) : sample 3 j.val = values 3 j.val := by
  fin_cases j <;> decide +kernel

theorem row4 (j : Fin 8) : sample 4 j.val = values 4 j.val := by
  fin_cases j <;> decide +kernel

theorem row5 (j : Fin 8) : sample 5 j.val = values 5 j.val := by
  fin_cases j <;> decide +kernel

theorem row6 (j : Fin 8) : sample 6 j.val = values 6 j.val := by
  fin_cases j <;> decide +kernel

theorem exact_minor (i j : Fin 8) : sample i.val j.val = values i.val j.val := by
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j
  · exact row6 j
  · exact row7 j

end FQHEResearch.JainK01Minor
