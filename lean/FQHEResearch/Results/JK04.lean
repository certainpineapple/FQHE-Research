import FQHEResearch.JainJK04Original

/-! JK04 · Signed uniform pseudopotential lists after subtraction of the scalar.
Uniformity includes small particle numbers; equality refers to kernels. -/

namespace FQHEResearch.Results.JK04

export FQHEResearch.JainJK04Original (literal_signed_minimum two_fifths_list)

export FQHEResearch.JainJK04Reduced (reducedAt_equal_kernel reducedAt_count reducedAt_levels
  literalAt_levels)

export FQHEResearch.JainJK04Budget (reducedAt_label reducedAt_distinct_labels
  reducedAt_rank_budget)

export FQHEResearch.JainJK04ReducedRank (reducedAt_physical multiplet_peak_rank_le)

export FQHEResearch.JainJK04MultipletLift (projector_lift)

export FQHEResearch.JainJK04SignedRank (signed_rank_lower)

end FQHEResearch.Results.JK04
