import FQHEResearch.StaticD01PlaneMinimum

/-! D01 · Static elimination for the two-level pair contact Hamiltonian. -/

namespace FQHEResearch.Results.D01

export FQHEResearch.StaticD01 (penrose_equations
  ker_D_le_ker_B adjoint_B adjoint_mem_range project_lift lift_equation
  complete_square static_minimum schur_gram schur_positive schur_kernel
  minimizer_iff unique_least_norm schur_bounds strongest_bound
  penalty_minimum tk_weight tk_normalization spinor_unit all_channels
  physicalMap_injective physical_inner fixed_LLL contact_zero_iff
  contact_energy physical_minimum physical_kernel)

export FQHEResearch.StaticD01.Positive (energy_zero)

export FQHEResearch.StaticD01.Plane (gaussian_density guiding_bound
  weightedPair_eval plane_energy plane_minimum)

end FQHEResearch.Results.D01
