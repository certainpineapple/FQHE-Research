import FQHEResearch.JainA01SpectatorRaising

/-! Spectator lowering, parallel to the raising decomposition of A01. -/

open scoped BigOperators
namespace FQHEResearch.ChargedB06
open FQHEResearch.JainA01SpectatorRaising
open FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalHilbert

variable {N M : ℕ} {J : Type*} [Fintype J]

attribute [local instance] Classical.typeDecidableEq


noncomputable def outerLowerMatrix (v' v : J→Fin (M+1)) : ℂ := by
  classical
  exact ∑ i,if sameOuterOutside i v v' then lowerEntry M (v' i) (v i) else 0

theorem outsideLower_tensor (e : Fin (N+1)≃Fin 6⊕J)
    (u u' : Config 5 M) (v v' : J→Fin (M+1)) :
    lowerMatrix (outsideSet e) (mergeCfg e u' v') (mergeCfg e u v)=
      if u=u' then outerLowerMatrix v' v else 0 := by
  classical
  unfold lowerMatrix outsideSet outerLowerMatrix
  rw [Finset.sum_map]
  have h (i : J) :
      localLower (outsideLabels e i) (mergeCfg e u' v') (mergeCfg e u v)=
        if u=u' then (if sameOuterOutside i v v' then lowerEntry M (v' i) (v i) else 0) else 0 := by
    unfold localLower
    rw [sameOutside_outer]
    by_cases hu:u=u' <;> simp [hu,mergeCfg,outsideLabels]
  simp_rw [h]
  by_cases hu:u=u' <;> simp [hu]

theorem lowerFlux_split (e : Fin (N+1)≃Fin 6⊕J) (f : FluxSpace N M) :
    lowerFlux Finset.univ f=lowerFlux (clusterSet e) f+lowerFlux (outsideSet e) f := by
  apply coeffVector_injective
  funext b
  simp only [lowerFlux_coeff,map_add,Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have h : lowerMatrix Finset.univ b a=lowerMatrix (clusterSet e) b a+lowerMatrix (outsideSet e) b a := by
    unfold lowerMatrix
    rw [← Finset.sum_union (cluster_outside_disjoint e),cluster_outside_union]
  rw [h]
  ring

/-- Actual spectator lowering mixes only the spectator tuples;
the local physical polynomial is otherwise untouched. -/
theorem spectatorExtract_outside_lower (e : Fin (N+1)≃Fin 6⊕J)
    (v : J→Fin (M+1)) (f : FluxSpace N M) :
    spectatorExtract e v (lowerFlux (outsideSet e) f)=
      ∑ w:J→Fin (M+1),outerLowerMatrix v w•spectatorExtract e w f := by
  classical
  apply coeffVector_injective
  funext u
  simp only [spectatorExtract_coeff,lowerFlux_coeff,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← (configProductEquiv e).sum_comp,Fintype.sum_prod_type]
  simp only [configProductEquiv,Equiv.coe_fn_mk,outsideLower_tensor]
  rw [Finset.sum_eq_single u]
  · simp
  · intro a _ ha
    simp [ha]
  · intro hu; exact False.elim (hu (Finset.mem_univ u))

end FQHEResearch.ChargedB06
