import FQHEResearch.StaticD03TKRegroup

/-! Three-body integer certificate, rows 0 through 4. -/

namespace FQHEResearch.StaticD03.TK

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem row_0 : ∀ j, alt withThird (northWord 0) (northWord j) =
    2^16 * north 0 j := by decide +kernel

theorem row_1 : ∀ j, alt withThird (northWord 1) (northWord j) =
    2^16 * north 1 j := by decide +kernel

theorem row_2 : ∀ j, alt withThird (northWord 2) (northWord j) =
    2^16 * north 2 j := by decide +kernel

theorem row_3 : ∀ j, alt withThird (northWord 3) (northWord j) =
    2^16 * north 3 j := by decide +kernel

theorem row_4 : ∀ j, alt withThird (northWord 4) (northWord j) =
    2^16 * north 4 j := by decide +kernel

end FQHEResearch.StaticD03.TK