import FQHEResearch.ChargedC02Signed

/-! C02 · Degeneracy for signed local terms on a single algebraic
branch in flux. In Rule, particle number is the first argument plus one. -/

namespace FQHEResearch.Results.C02

export FQHEResearch.ChargedC02 (Branch AlgebraicChannel AlgebraicBlocks Rule
  closed_blocks channel_transfer blocks_transfer joined one_count two_count)
export FQHEResearch.ChargedC02.Branch (eq_zero_of_cofinal kernel_transfer)
export FQHEResearch.ChargedC02.Rule (hamiltonian ClosedEigen multiplicity
  closed_silent silent termwise inclusion hole_bound many_holes
  one_hole two_holes signed_degeneracy)

end FQHEResearch.Results.C02
