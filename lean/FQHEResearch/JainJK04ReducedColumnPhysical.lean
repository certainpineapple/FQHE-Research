import FQHEResearch.JainA06PhysicalMinimum

namespace FQHEResearch.JainJK04ReducedRank
open JainA06 JainA02PhysicalHilbert JainA02FluxBasis

theorem column_physical {p k : ℕ} (hp : 1≤p) (M : ℕ) (hl : 2≤k) (hu : k≤4) :
    Physical p (singleColumn M hp hl hu) := by
  exact physical_realize (column_spec hp hl hu).2.1.stats

end FQHEResearch.JainJK04ReducedRank
