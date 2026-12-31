import FQHEResearch.JainA06PhysicalMinimum

namespace FQHEResearch.JainJK04ReducedRank
open JainA06 JainA02PhysicalHilbert JainA02FluxBasis

theorem pair_physical (M p : ℕ) (i : PairIndex p) :
    Physical p (pairDirection M p i) := by
  have hd : pairDeficit p i % 2=(p-1)%2:=by unfold pairDeficit; omega
  exact physical_realize (Delta_stats hd)

end FQHEResearch.JainJK04ReducedRank
