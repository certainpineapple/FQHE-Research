import FQHEResearch.ChargedC01Model
import FQHEResearch.ChargedC01Uniform

/-! C01 · Many-hole bounds from fixed local highest-weight conditions.
The condition index k and the ambient index n each count from zero.
For h holes the particle number is 2*s+h+4, with effective flux s+h. -/

namespace FQHEResearch.Results.C01

export FQHEResearch.ChargedC01 (Condition Represents Admissible
  common nullspace zeroModes inclusion zeroModes_eq U_le_common U_hamiltonian
  common_eq_sector common_finrank distinctCount distinctCount_eq
  short_family label_card W_bound common_bound positive_bound many_holes
  two_W two_capped two_common two_positive two_holes
  ratio_limit common_liminf positive_liminf fixed_holes)
export FQHEResearch.ChargedC01.Condition (direction term Closed duality represents admissible)

end FQHEResearch.Results.C01
