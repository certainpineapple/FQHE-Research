import FQHEResearch.JainA06Tensor

/-! §13. A01's spectator tensor calculation for arbitrary cluster size.
The inner ladder may act on any subcluster of the extracted particles. -/

open scoped BigOperators
namespace FQHEResearch.JainA06
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxHilbert
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02PhysicalRelative

variable {N M k : ℕ} {J : Type*} [Fintype J]

variable (S : Finset (Fin (k+1)))

theorem raiseMatrix_tensor (e : Fin (N+1)≃Fin (k+1)⊕J)
    (u u' : Config k M) (v v' : J→Fin (M+1)) :
    raiseMatrix (S.map (inside e)) (mergeCfg e u' v') (mergeCfg e u v)=
      if v=v' then raiseMatrix S u' u else 0 := by
  classical
  unfold raiseMatrix
  rw [Finset.sum_map]
  simp_rw [localRaise_tensor]
  by_cases h:v=v' <;> simp [h]

theorem lowerMatrix_tensor (e : Fin (N+1)≃Fin (k+1)⊕J)
    (u u' : Config k M) (v v' : J→Fin (M+1)) :
    lowerMatrix (S.map (inside e)) (mergeCfg e u' v') (mergeCfg e u v)=
      if v=v' then lowerMatrix S u' u else 0 := by
  classical
  unfold lowerMatrix
  rw [Finset.sum_map]
  simp_rw [localLower_tensor]
  by_cases h:v=v' <;> simp [h]

theorem configTwiceZ_tensor (e : Fin (N+1)≃Fin (k+1)⊕J) (u : Config k M) (v : J→Fin (M+1)) :
    configTwiceZ (S.map (inside e)) (mergeCfg e u v)=configTwiceZ S u := by
  unfold configTwiceZ configDeficit
  rw [Finset.card_map]
  rw [Finset.sum_map]
  simp [mergeCfg,inside]

/-- Exact coefficient extraction at one full spectator tuple. -/
noncomputable def slice (e : Fin (N+1)≃Fin (k+1)⊕J) (v : J→Fin (M+1)) :
    FluxSpace N M→ₗ[ℂ]FluxSpace k M where
  toFun f:=vectorPoly (fun u=>coeffVector f (mergeCfg e u v))
  map_add' f g:=by
    apply coeffVector_injective
    funext a
    simp only [coeff_vectorPoly,map_add,Pi.add_apply]
  map_smul' c f:=by
    apply coeffVector_injective
    funext a
    simp only [coeff_vectorPoly,map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]

theorem slice_coeff (e : Fin (N+1)≃Fin (k+1)⊕J) (v : J→Fin (M+1))
    (f : FluxSpace N M) (u : Config k M) :
    coeffVector (slice e v f) u=coeffVector f (mergeCfg e u v) := by
  change coeffVector (vectorPoly _) u=_
  rw [coeff_vectorPoly]

theorem slice_raise (e : Fin (N+1)≃Fin (k+1)⊕J) (v : J→Fin (M+1)) (f : FluxSpace N M) :
    slice e v (raiseFlux (S.map (inside e)) f)=raiseFlux S (slice e v f) := by
  classical
  apply coeffVector_injective
  funext u
  rw [slice_coeff,raiseFlux_coeff,raiseFlux_coeff]
  rw [← (configProductEquiv e).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [configProductEquiv,Equiv.coe_fn_mk,raiseMatrix_tensor,slice_coeff]
  rw [Finset.sum_eq_single v]
  · simp
  · intro v' _ hv; simp [hv]
  · intro hv; exact False.elim (hv (Finset.mem_univ v))

theorem slice_lower (e : Fin (N+1)≃Fin (k+1)⊕J) (v : J→Fin (M+1)) (f : FluxSpace N M) :
    slice e v (lowerFlux (S.map (inside e)) f)=lowerFlux S (slice e v f) := by
  classical
  apply coeffVector_injective
  funext u
  rw [slice_coeff,lowerFlux_coeff,lowerFlux_coeff]
  rw [← (configProductEquiv e).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [configProductEquiv,Equiv.coe_fn_mk,lowerMatrix_tensor,slice_coeff]
  rw [Finset.sum_eq_single v]
  · simp
  · intro v' _ hv; simp [hv]
  · intro hv; exact False.elim (hv (Finset.mem_univ v))

theorem slice_z (e : Fin (N+1)≃Fin (k+1)⊕J) (v : J→Fin (M+1)) (f : FluxSpace N M) :
    slice e v (zFlux (S.map (inside e)) f)=zFlux S (slice e v f) := by
  apply coeffVector_injective
  funext u
  rw [slice_coeff,zFlux_coeff,zFlux_coeff,configTwiceZ_tensor,slice_coeff]

noncomputable def sliceH (e : Fin (N+1)≃Fin (k+1)⊕J) (v : J→Fin (M+1)) :
    H N M→ₗ[ℂ]H k M :=
  (physicalEquiv k M).toLinearMap.comp
    ((slice e v).comp (physicalEquiv N M).symm.toLinearMap)

theorem sliceH_apply (e : Fin (N+1)≃Fin (k+1)⊕J) (v : J→Fin (M+1)) (f : FluxSpace N M) :
    sliceH e v (physicalEquiv N M f)=physicalEquiv k M (slice e v f) := by
  simp [sliceH]

theorem slice_descend (e : Fin (N+1)≃Fin (k+1)⊕J) (v : J→Fin (M+1))
    (f : FluxSpace N M) (r : ℕ) :
    slice e v (descent (lowerFlux (S.map (inside e))) r f)=
      descent (lowerFlux S) r (slice e v f) := by
  induction r with
  | zero=>rfl
  | succ r ih=>rw [descent,slice_lower,ih,descent]

end FQHEResearch.JainA06
