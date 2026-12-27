import FQHEResearch.JainA04LiteralD

open Matrix
namespace FQHEResearch.JainA04LiteralDPhysical
open FQHEResearch.JainA04LiteralD
open FQHEResearch.JainA04LiteralMatrices
open FQHEResearch.JainLocalTransfer

/-- The literal matrix contractions are exactly the already
kernel-verified Eq8 physical weighted segment values; no segment
calculation is repeated. k+1 is the length of the D segment. -/
theorem literal_D_agrees_Eq8 (q : ℝ) (hq : q≠0) (hX : parameter q≠0) (k : ℕ) :
    Matrix.dotProduct (Matrix.vecMul e (MD (parameter q)^(k+1))) e =
      dSegment q k 1 1 ∧
    Matrix.dotProduct (Matrix.vecMul (rowVector (parameter q,2-parameter q))
      (MD (parameter q)^(k+1))) e / parameter q =
      dSegment q k (2/parameter q) 1 ∧
    Matrix.dotProduct (Matrix.vecMul e (MD (parameter q)^(k+1)))
      (endpointColumn (parameter q)) / parameter q =
      dSegment q k 1 (2/parameter q) ∧
    Matrix.dotProduct (Matrix.vecMul (rowVector (parameter q,2-parameter q))
      (MD (parameter q)^(k+1))) (endpointColumn (parameter q)) / (parameter q)^2 =
      dSegment q k (2/parameter q) (2/parameter q) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [interior,dSegment_interior q hq k]
  · rw [(endpoint (parameter q) hX (k+1)).1,(dSegment_endpoint q hq hX k).1]
  · rw [(endpoint (parameter q) hX (k+1)).2,(dSegment_endpoint q hq hX k).2]
  · rw [allD_raw,dSegment_all q hq hX k]

end FQHEResearch.JainA04LiteralDPhysical
