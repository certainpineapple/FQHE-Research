import FQHEResearch.JainA06TensorRange
import FQHEResearch.JainA06Threshold
import FQHEResearch.JainA06PhysicalMinimum
import FQHEResearch.JainA06Consequences
import FQHEResearch.JainA06ShellMinimum

/-! A06 · Equal kernels at every flux and the two minimum list sizes
of Paper I, §§13–14. Particle and subset indices count from zero. -/

namespace FQHEResearch.Results.A06

export FQHEResearch.JainA06 (slice_relative_iff column_line column_spec column_bound)
export FQHEResearch.JainA06 (tensor_span_eq projector_tensor projector_positive six_subset_eq)
export FQHEResearch.JainA06 (pair_present_iff column_present_iff six_present_iff)
export FQHEResearch.JainA06 (column_relative_iff reduced_relative_iff reduced_equal_kernel)
export FQHEResearch.JainA06 (reduced_closed_shell reduced_lower_flux)
export FQHEResearch.JainA06 (reduced_count reduced_physical reduced_nonzero six_witness)
export FQHEResearch.JainA06 (equal_kernel_lower_bound minimum_equal_kernel minimum_physical)
export FQHEResearch.JainA06 (shell_hamiltonian positive_shell_lower_bound four_terms_kernel minimum_closed_shells)

end FQHEResearch.Results.A06
