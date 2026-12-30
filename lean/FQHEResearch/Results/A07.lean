import FQHEResearch.JainA07Orders
import FQHEResearch.JainA07Norm
import FQHEResearch.JainA07Four
import FQHEResearch.JainA07Spectrum

/-! A07 · Paper I, §§15–19. The area coordinates are
x = |w|²/(1+|w|²) and t = arg(w)/(2π). The physical state space
has N+1 particles and single-orbital flux cap M.

The all-subset formula uses the contact of Eq. (108) for arbitrary
multiplets. For the reduced list, explicit_integral uses the three
six-body rows of Eq. (111) on states of the given exchange character.
The one-group formulas include the square root of the subset count. -/

namespace FQHEResearch.Results.A07

export FQHEResearch.JainA07 (radial_choose phase_integral sphere_pair chart_weight)
export FQHEResearch.JainA07 (spin_eq descendant_orthogonal descendant_square descendant_zero)
export FQHEResearch.JainA07 (D_coeff_zero differential_order reduced_orders differential_readout)
export FQHEResearch.JainA07 (Z_weighted Z_rows Z_positive six_Z_positive normalization_square)
export FQHEResearch.JainA07 (lower_coeff highest_series highest_read six_absent)
export FQHEResearch.JainA07 (label_eq six_formula six_order six_readout sixD_eq)
export FQHEResearch.JainA07 (local_resolution contact_resolution multiply_contact)
export FQHEResearch.JainA07 (annihilate_absent annihilate_integral annihilate_six_integral)
export FQHEResearch.JainA07 (derivative_integral reduced_integral explicit_integral)
export FQHEResearch.JainA07 (example_ne example_stats example_full example_selected distinct_projectors)
export FQHEResearch.JainA07 (trace_gap positive_trace_gap positive_spectra_ne)

end FQHEResearch.Results.A07
