import FQHEResearch.JainA07Section
import FQHEResearch.JainA07Spectators

/-! Equations (104)–(105) for a fixed cluster, with all its spectators
and without imposing any exchange or lower-channel conditions. -/

namespace FQHEResearch.JainA07
open JainA02PhysicalHilbert JainA06

variable {N k M : ℕ} {J : Type*} [Fintype J]
  (e : Fin (N+1) ≃ Fin (k+1) ⊕ J) (q : Direction k M)

omit [Fintype J] in
theorem pass_space_iff (x : H N M) :
    x ∈ passSpace e q ↔ ∀ v, Pass q (sliceH e v x) := by
  simp only [passSpace,Submodule.mem_iInf,Submodule.mem_comap,excluded_orthogonal,forall_const]

variable [DecidableEq J]

theorem projector_assemble (g : H N M) :
    projector e q g = assemble e (fun v => pick q (sliceH e v g)) := by
  apply Submodule.eq_orthogonalProjection_of_mem_orthogonal (K := (passSpace e q)ᗮ)
  · rw [Submodule.mem_orthogonal]
    intro x hx
    rw [tensor_inner e]
    apply Finset.sum_eq_zero
    intro v _
    rw [slice_assemble,pick_orthogonal q ((pass_space_iff e q x).mp hx v),mul_zero]
  · rw [Submodule.orthogonal_orthogonal,pass_space_iff]
    intro v
    rw [map_sub,slice_assemble]
    exact pass_pick q _

theorem slice_projector (g : H N M) (v : J → Fin (M+1)) :
    sliceH e v (projector e q g) = pick q (sliceH e v g) := by
  rw [projector_assemble,slice_assemble]

noncomputable def contact (f g : H N M) (x t : ℝ) : ℂ :=
  ∑ v, spectatorWeight v * localPair q (sliceH e v f) (sliceH e v g) x t

theorem contact_regular (f g : H N M) : Regular (contact e q f g) :=
  regular_sum _ fun _ => (regular_local _ _ _).const_mul _

theorem contact_resolution (f g : H N M) :
    sphere (contact e q f g) = @inner ℂ _ _ f (projector e q g) := by
  unfold contact
  rw [sphere_sum (fun v x t => spectatorWeight v *
    localPair q (sliceH e v f) (sliceH e v g) x t)
    (fun _ => (regular_local _ _ _).const_mul _),tensor_inner e]
  apply Finset.sum_congr rfl
  intro v _
  rw [sphere_const_mul,local_resolution,slice_projector]

end FQHEResearch.JainA07