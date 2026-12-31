import FQHEResearch.JainJK04ReducedRank

namespace FQHEResearch.JainJK04MultipletLift
open JainA06 JainA07 JainA02PhysicalHilbert
open JainJK04ReducedRank JainJK04SignedLift JainJK04SignedTotal

variable {N k M : ℕ} {J : Type*} [Fintype J]

/-- The local orthogonal multiplet projection is exactly the
arbitrary signed-net tensor lift instantiated on that projector. -/
theorem projector_lift (e : Fin (N+1)≃Fin (k+1)⊕J) (q : Direction k M) :
    projector e q=liftLocal e (multipletOperator q) := by
  classical
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply slice_separates e
  intro v
  rw [map_sub,slice_projector,liftLocal_slice,multipletOperator_pick,sub_self]

end FQHEResearch.JainJK04MultipletLift
