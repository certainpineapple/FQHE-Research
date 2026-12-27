import FQHEResearch.JainA05Sharp
import FQHEResearch.JainA05RankStabilityChannels

/-! A05 · Six-body minimality at fixed cutoff. The finite-sphere
argument works for all p ≥ 1. The planar rank-stability criterion
is provided separately and is not an assumption of minimality. -/

namespace FQHEResearch.Results.A05

export FQHEResearch.JainA05LocalEquality (U_eq_K)
export FQHEResearch.JainA05RankStability.Exterior (physicalNative_slice
  physicalNative_slice_eventual)
export FQHEResearch.JainA05RankStability (channel_threshold)
export FQHEResearch.JainA05ProbeCancellation (isolate)
export FQHEResearch.JainA05ProbeWindow (detector_on_window)
export FQHEResearch.JainA05TopBlock (top_block top_subset)
export FQHEResearch.JainA05Descent (termwise)
export FQHEResearch.JainA05Inclusion (obstruction)
export FQHEResearch.JainA05AnyOrder (all_orders)
export FQHEResearch.JainA05SixParent (original_six_suffices)
export FQHEResearch.JainA05SixExistence (parent_line six_suffices)
export FQHEResearch.JainA05Minimality (fixed_cutoff necessary original_minimality)

export FQHEResearch.JainA05ParentUniform (parent_uniform uniform_suffices)
export FQHEResearch.JainA05Sharp (sharp_iff)

end FQHEResearch.Results.A05
