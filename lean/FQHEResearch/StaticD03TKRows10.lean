import FQHEResearch.StaticD03TKRegroup

/-! Three-body integer certificate, rows 10 through 14. -/

namespace FQHEResearch.StaticD03.TK

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem row_10 : ∀ j, alt withThird (northWord 10) (northWord j) =
    2^16 * north 10 j := by decide +kernel

theorem row_11 : ∀ j, alt withThird (northWord 11) (northWord j) =
    2^16 * north 11 j := by decide +kernel

theorem row_12 : ∀ j, alt withThird (northWord 12) (northWord j) =
    2^16 * north 12 j := by decide +kernel

theorem row_13 : ∀ j, alt withThird (northWord 13) (northWord j) =
    2^16 * north 13 j := by decide +kernel

theorem row_14 : ∀ j, alt withThird (northWord 14) (northWord j) =
    2^16 * north 14 j := by decide +kernel

end FQHEResearch.StaticD03.TK