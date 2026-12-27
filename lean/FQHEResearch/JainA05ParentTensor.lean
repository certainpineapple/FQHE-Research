import FQHEResearch.JainA05ParentBlocks

/-! Paper I, §§8 and 13. Both kinds of local orthogonal projectors
commute with extraction at every complete spectator configuration. -/

namespace FQHEResearch.JainA05ParentTensor
open JainA02PhysicalHilbert JainA02PhysicalH0 JainA02FluxBasis JainA02PhysicalAdjoint
open JainA02AngularProjector JainA02PhysicalRelative JainA02FluxHilbert
open JainA05Rotation JainA05ParentBlocks JainA06

variable {n k M : ℕ} {J : Type} [Fintype J] (e : Fin (n+1) ≃ Fin (k+1) ⊕ J)

theorem slice_low_project (v : J → Fin (M+1)) (c : ℕ) (x : H n M) :
    lowProjector Finset.univ c (sliceH e v x) =
      sliceH e v (lowProjector (Finset.univ.map (inside e)) c x) := by
  apply commute _ _ (sliceH e v) (slice_low e Finset.univ v c)
  intro y hy
  have ho : inside e 0 ∈ Finset.univ.map (inside e) :=
    Finset.mem_map_of_mem _ (Finset.mem_univ _)
  rw [low_orthogonal_eq_relative _ _ ho,relative_equals_highest_sectors _ _ ho] at hy
  rw [low_orthogonal_eq_relative _ 0 (Finset.mem_univ _),
    relative_equals_highest_sectors _ 0 (Finset.mem_univ _)]
  exact slice_high e _ v c y hy

open Classical in
theorem slice_tensor (v w : J → Fin (M+1)) (y : H k M) :
    sliceH e v (tensorOrbital e w y) = if v = w then y else 0 := by
  obtain ⟨g,rfl⟩ := (physicalEquiv k M).surjective y
  have hm : (if v = w then physicalEquiv k M g else 0) =
      physicalEquiv k M (if v = w then g else 0) := by
    split
    · rfl
    · exact (physicalEquiv k M).map_zero.symm
  rw [tensorOrbital,sliceH_apply,LinearEquiv.symm_apply_apply,hm]
  apply congrArg (physicalEquiv k M)
  apply coeffVector_injective
  funext a
  rw [slice_coeff,coeff_vectorPoly,inner_merge,outer_merge]
  split <;> simp

theorem slice_projector (v : J → Fin (M+1)) (d : Direction k M) (x : H n M) :
    project (multi d) (sliceH e v x) = sliceH e v (projector e d x) := by
  classical
  rw [projector_tensor]
  apply commute _ _ (sliceH e v)
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w,r,rfl⟩ := hy
      rw [slice_tensor]
      split
      · exact multi_mem d r
      · exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  · intro y hy
    rw [← tensor_span_eq,Submodule.orthogonal_orthogonal,passSpace] at hy
    exact (Submodule.mem_iInf _).mp hy v

end FQHEResearch.JainA05ParentTensor
