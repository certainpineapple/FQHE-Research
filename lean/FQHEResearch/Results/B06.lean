import FQHEResearch.ChargedB06Exact

/-! B06 · Small-shell counts for every positive integer p.
The physical spaces use N−1 as the first index. SpinSum lists the
integer spins of pairwise orthogonal irreducible multiplets.
The class map identifies the orthogonal complement in B.28 with
the actual quotient and intertwines the three rotation generators. -/

namespace FQHEResearch.Results.B06

export FQHEResearch.ChargedB06
  (SmallShells small_shells seven eight peaks multiplicity SpinSum
   seven_dimension eight_dimension seven_decomposition eight_decomposition
   cf_decomposition cf_spins remainder remainder_dimension remainder_spins
   remainder_decomposition quotientSpace quotient_dimension
   classMap classEquiv rotation_equiv)

export FQHEResearch.ChargedB06
  (H0_iff_leading physical_iff peak_dimension kernel_invariant
   seven_spin eight_spin eight_above seven_multiplicities eight_multiplicities)

export FQHEResearch.ChargedB06.Shell
  (cf cf_le cf_invariant cf_dimension cf_image ordinary_image
   projected_independent occupations_exhaust occupation_dimensions
   lowest_image magnetic_count two_level_spins)

end FQHEResearch.Results.B06
