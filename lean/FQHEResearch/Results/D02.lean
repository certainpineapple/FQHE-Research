import FQHEResearch.StaticD02Exact
import FQHEResearch.StaticD02Counts
import FQHEResearch.StaticD02Filled
import FQHEResearch.StaticD02Branches

/-! D02 · Exact sphere kernel of the static two-level contact operator. -/

namespace FQHEResearch.Results.D02

export FQHEResearch.StaticD02 (all_flux_kernel
  slice_tests entries_vanish extract_J descend multiply_vanish
  delta_product parent_product parent_injective factorization_iff
  parent_kernel parent_rank projected_kernel
  project_overlap read_coeff read_injective arbitrary_projection
  actual_projection cf_kernel mem_kernel_iff canonical_projection
  canonical_range canonical_kernel read_cf_kernel read_mem_iff
  canonical_injective canonical_rank projected_injective read_kernel projected_rank
  lower_eq lower_rank upper_rank level_lower level_upper
  orbit_state orbit_evaluation slater_det projected_slater_span projected_slater_independent
  filled_shell occupied_iff wedgeBasis_apply hole_lift holeBasis_apply
  hole_independent hole_span hole_branches
  rank_at closed_shell single_hole single_particle added_flux)

end FQHEResearch.Results.D02
