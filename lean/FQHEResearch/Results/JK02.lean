import FQHEResearch.JainJK02DirectionNonzero
import FQHEResearch.JainJK02FourBoundary
import FQHEResearch.JainJK02FourEndpoint

/-! JK02 · Lower-body kernel and the exact six-body selection on the real segment.
For four particles, see also nativeFour_ne, nativeFour_mem and
originalH_four_lower_flux in A01 and four_physical_singlet in A02. -/

namespace FQHEResearch.Results.JK02

export FQHEResearch.JainJK02Original (physicalCurve_val physicalCurve_ne lowerKernel_dim
  lowerKernel_iff lowerKernel_singlet physicalCurve_selected literalH_lower_flux)

export FQHEResearch.JainJK02LiteralHamiltonian (literalH_expectation subsetAt_zero_iff
  literalH_kernel_eq literalH_curve_line)

export FQHEResearch.JainJK02Curve (curveState_value curveState_sample arcSpan_eq_W)

export FQHEResearch.JainJK02Distinct (curve_nonzero_all curve_ray_injective)

export FQHEResearch.JainJK02RieszAt (rawLocalRieszAt_inner localDirectionAt_mem
  localDirectionAt_inner)

export FQHEResearch.JainJK02NormalizedMultiplet (directionAt_spin directionAt_projector_zero
  normalizedDesc_literal normalizedDesc_rank_one normalizedDesc_sum)

export FQHEResearch.JainJK02MatchingInterpolation (curve_matching)

export FQHEResearch.JainJK02MatchingRegular (literal_matching_regular_unique)

export FQHEResearch.JainJK02NativeMatchingSample (curve_sample_matching)

export FQHEResearch.JainJK02FourBoundary (literalH_four_eq_lower literalH_four_line)

export FQHEResearch.JainA02FourCompletion (four_eq_line)

export FQHEResearch.JainA01LowerFlux (original_lower_flux_no_zero)

export FQHEResearch.JainJK02DirectionNonzero (directionalQAt_zero_direction localDirectionAt_ne)

export FQHEResearch.JainJK02FourSample (four_det_raw fourScale_ne four_det_scaled
  four_matching_sample)

export FQHEResearch.JainJK02FourInterpolation (four_eval_witness four_matching_cross
  four_matching_line)

export FQHEResearch.JainJK02FourEndpoint (matching_empty_only z4_injective field4
  matchingMatrix_z4 numericMatrix_det four_endpoint_nonzero four_matching_endpoint)

end FQHEResearch.Results.JK02
