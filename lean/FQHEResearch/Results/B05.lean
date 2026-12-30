import FQHEResearch.ChargedB05Complete

/-! B05 · Two extra exciton multiplets on the sphere.
The spin labels in Multiplet are doubled. Both the raw B.15
polynomials and the orthogonal representatives give 4n−8
independent directions modulo the complete B01 image. -/

namespace FQHEResearch.Results.B05

export FQHEResearch.Exciton (ordinary sector polynomial e second ratio third
  promote_e promote_second coherent promoted IntegralInput normFactor_ne
  rowsA rowsB rowsD eta firstExciton secondExciton first_formula second_formula
  three_inputs first_peak second_peak Peak ladder band ZeroMode Multiplet
  family orbit orbit_mod EvenState Directions excitons classes TwoBranches
  two_extra_branches)

namespace Peak
export FQHEResearch.Exciton.Peak (terminates casimir orthogonal disjoint
  band_dimension band_invariant band_irreducible band_casimir)
end Peak

end FQHEResearch.Results.B05
