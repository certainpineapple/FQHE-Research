import FQHEResearch.JainJK04SignedRank
import FQHEResearch.JainA06PhysicalMinimum

namespace FQHEResearch.JainJK04ReducedRank
open JainA06 JainA07 JainA08Occupation JainA02PhysicalHilbert JainA02FluxBasis
open JainA01HighestProjection JainA02PhysicalAdjoint JainA02FluxOperators JainA02LadderAlgebra
open JainA01LocalRieszDirection JainJK02NormalizedMultiplet JainJK02RieszAt
open JainJK04Reduced JainJK04SignedRank

variable {k M : ℕ}

noncomputable def multipletOperator (q : Direction k M) : H k M→ₗ[ℂ]H k M :=
  (excluded (fun _ : Unit=>q)).subtype.comp
    (excluded (fun _ : Unit=>q)).orthogonalProjection.toLinearMap

theorem multipletOperator_pick (q : Direction k M) (x : H k M) :
    multipletOperator q x=pick q x := by
  apply Submodule.eq_orthogonalProjection_of_mem_orthogonal (K:=excluded (fun _ : Unit=>q))
  · rw [← Submodule.orthogonal_orthogonal (excluded (fun _ : Unit=>q)),Submodule.mem_orthogonal]
    intro y hy
    exact pick_orthogonal q ((excluded_orthogonal _ y).mp hy ()) x
  · rw [excluded_orthogonal]
    intro _
    exact pass_pick q x

end FQHEResearch.JainJK04ReducedRank
