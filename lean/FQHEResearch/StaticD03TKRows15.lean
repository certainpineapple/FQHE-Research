import FQHEResearch.StaticD03TKRegroup

/-! Three-body integer certificate, rows 15 through 18. -/

namespace FQHEResearch.StaticD03.TK

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem row_15 : ∀ j, alt withThird (northWord 15) (northWord j) =
    2^16 * north 15 j := by decide +kernel

theorem row_16 : ∀ j, alt withThird (northWord 16) (northWord j) =
    2^16 * north 16 j := by decide +kernel

theorem row_17 : ∀ j, alt withThird (northWord 17) (northWord j) =
    2^16 * north 17 j := by decide +kernel

theorem row_18 : ∀ j, alt withThird (northWord 18) (northWord j) =
    2^16 * north 18 j := by decide +kernel

end FQHEResearch.StaticD03.TK