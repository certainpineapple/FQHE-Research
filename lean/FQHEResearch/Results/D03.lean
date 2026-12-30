import FQHEResearch.StaticD03SchurLimit
import FQHEResearch.StaticD03SpinorContact
import FQHEResearch.StaticD03ShellMass
import FQHEResearch.StaticD03Bridge
import FQHEResearch.StaticD03ClusterLimit
import FQHEResearch.StaticD03Channels

/-! D03 · Nonadditivity at opposite poles for five particles.
The sphere parameter is the positive magnetic flux in quanta.
The exponent of the active Vandermonde inputs is p−1. -/

namespace FQHEResearch.Results.D03

export FQHEResearch.StaticD03.Plane (active_pair_jet pair_unit
  inactive_triple inactive_pair lifted_zero lifted_project trimer_zero)

export FQHEResearch.StaticD03.Chart (difference_pos deltaP_pos
  spinor_expansion weight_flux)

export FQHEResearch.StaticD03.TK (planar_difference exact_difference)

export FQHEResearch.StaticD03.Sphere (orbital_taylor physical_integral
  lower_mass upper_mass upper_edge shells_orthogonal constraints free_cover
  normalization input_positive operator_minimum schur_value cross_decay
  strict_limit zero_limit mixed_limit opposite_poles tk_fraction tk_opposite_poles
  mixed_schur_limit five_body_limit tk_five_body_limit)

end FQHEResearch.Results.D03