import FQHEResearch.StaticD03TKRegroup

/-! Three-body integer certificate, rows 5 through 9. -/

namespace FQHEResearch.StaticD03.TK

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem row_5 : ∀ j, alt withThird (northWord 5) (northWord j) =
    2^16 * north 5 j := by decide +kernel

theorem row_6 : ∀ j, alt withThird (northWord 6) (northWord j) =
    2^16 * north 6 j := by decide +kernel

theorem row_7 : ∀ j, alt withThird (northWord 7) (northWord j) =
    2^16 * north 7 j := by decide +kernel

theorem row_8 : ∀ j, alt withThird (northWord 8) (northWord j) =
    2^16 * north 8 j := by decide +kernel

theorem row_9 : ∀ j, alt withThird (northWord 9) (northWord j) =
    2^16 * north 9 j := by decide +kernel

end FQHEResearch.StaticD03.TK