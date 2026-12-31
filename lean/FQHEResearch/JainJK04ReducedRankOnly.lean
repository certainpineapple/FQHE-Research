import FQHEResearch.JainJK04ReducedPeak
import FQHEResearch.JainA06PhysicalMinimum

namespace FQHEResearch.JainJK04ReducedRank
open JainA06 JainA07 JainA08Occupation JainA02PhysicalHilbert JainA02FluxBasis
open JainA01HighestProjection JainA02PhysicalAdjoint JainA02FluxOperators JainA02LadderAlgebra
open JainA01LocalRieszDirection JainJK02NormalizedMultiplet JainJK02RieszAt
open JainJK04Reduced JainJK04SignedRank

variable {k M : ℕ}

theorem multiplet_peak_rank_le (q : Direction k M) (p d : ℕ) :
    Module.finrank ℂ (LinearMap.range ((multipletOperator q).comp (physicalPeak p k M d).subtype))≤1 := by
  have hle : LinearMap.range ((multipletOperator q).comp (physicalPeak p k M d).subtype)≤
      Submodule.span ℂ ({q.v} : Set (H k M)) := by
    rintro _ ⟨x,rfl⟩
    exact multiplet_peak_line q x.prop.1
  have hs : Module.finrank ℂ (Submodule.span ℂ ({q.v} : Set (H k M)))≤1 := by
    simpa using finrank_span_le_card (R:=ℂ) ({q.v} : Set (H k M))
  exact (Submodule.finrank_mono hle).trans hs

end FQHEResearch.JainJK04ReducedRank
