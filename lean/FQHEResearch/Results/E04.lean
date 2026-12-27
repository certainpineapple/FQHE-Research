import FQHEResearch.LaughlinE04Sphere

/-! E04 · Polar orbital ranks for every odd m = 2r−1 ≥ 3.
The reduced density matrix traces out all southern occupations.
Its orbital sum is m * (a.choose 2) + d for the nonnegative shifts. -/

namespace FQHEResearch.Results.E04

export FQHEResearch.LaughlinE04 (sphere_polar_wave scaled_density_rank
  window_finrank nondegenerate schmidt_expansion reduced_rank polar_rank
  negative_width_rank below_root_rank vacuum_rank vacuum_positive_sum)

end FQHEResearch.Results.E04
