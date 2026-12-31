import FQHEResearch.JainJK02NormalizedMultiplet
import FQHEResearch.JainA06PhysicalMinimum

namespace FQHEResearch.JainJK04ReducedRank
open JainA06 JainJK02NormalizedMultiplet JainJK02RieszAt JainA01LocalRieszDirection

theorem direction_physical (p M : ℕ) (t : ℂ) : Physical p (directionAt p M t) := by
  exact (exchange_mem p M _).mp (localDirectionAt_mem p M t).2

end FQHEResearch.JainJK04ReducedRank
