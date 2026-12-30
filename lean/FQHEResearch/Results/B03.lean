import FQHEResearch.ChargedB03Reduced
import FQHEResearch.ChargedB03OccupationBranches
import FQHEResearch.ChargedB03Projection

/-! B03 · The complete single-hole kernel and its reduced counterpart. -/

namespace FQHEResearch.Results.B03

export FQHEResearch.SingleHole (sphere sphere_eq kernel kernel_iff kernel_contact kernel_le
  upperHole lowerHole dressedHole input coherent_pure upper_hole lower_hole dressed_hole
  Peak Identified Multiplet Decomposition
  complete_single_hole dimension reducedKernel reduced_eq reduced_dimension reduced_single_hole
  occupationSpace occupation_le occupation_invariant upper_occupation lower_occupation
  upper_branch_occupation lower_branch_occupation complete_occupied)

namespace Peak
export FQHEResearch.SingleHole.Peak (endpoints orthogonal dimension casimir multiplet)
end Peak

export FQHEResearch.SingleHole (projection_two dressed_physical projection_three)

end FQHEResearch.Results.B03
