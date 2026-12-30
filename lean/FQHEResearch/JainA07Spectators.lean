import FQHEResearch.JainA06Projector

/-! Orthogonal spectator expansion in the physical sphere metric.
The spectator labels may be empty, so this covers a full cluster. -/

namespace FQHEResearch.JainA07
open JainA02FluxBasis JainA02FluxHilbert JainA02PhysicalHilbert JainA02PhysicalAdjoint JainA06

variable {N k M : ℕ} {J : Type*} (e : Fin (N+1) ≃ Fin (k+1) ⊕ J)

noncomputable def assemble (F : (J → Fin (M+1)) → H k M) : H N M :=
  physicalEquiv N M (vectorPoly (fun a => coeffVector
    ((physicalEquiv k M).symm (F (outerCfg e a))) (innerCfg e a)))

variable [Fintype J]

theorem slice_assemble (F : (J → Fin (M+1)) → H k M) (v : J → Fin (M+1)) :
    sliceH e v (assemble e F) = F v := by
  rw [assemble,sliceH_apply]
  apply (physicalEquiv k M).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply coeffVector_injective
  funext u
  rw [slice_coeff,coeff_vectorPoly,inner_merge,outer_merge]

noncomputable def spectatorWeight (v : J → Fin (M+1)) : ℂ :=
  ∏ i, orbitalWeight M (v i)

theorem merge_weight (u : Config k M) (v : J → Fin (M+1)) :
    configWeight N M (mergeCfg e u v) = configWeight k M u * spectatorWeight v := by
  rw [configWeight,← e.symm.prod_comp,Fintype.prod_sum_type]
  simp [mergeCfg,configWeight,spectatorWeight]

theorem tensor_inner [DecidableEq J] (f g : H N M) :
    @inner ℂ _ _ f g =
      ∑ v, spectatorWeight v * @inner ℂ _ _ (sliceH e v f) (sliceH e v g) := by
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective f
  obtain ⟨g,rfl⟩ := (physicalEquiv N M).surjective g
  simp only [sliceH_apply,physical_inner,weightedInner,slice_coeff]
  rw [← (configProductEquiv e).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [configProductEquiv,Equiv.coe_fn_mk,merge_weight]
  ring

end FQHEResearch.JainA07