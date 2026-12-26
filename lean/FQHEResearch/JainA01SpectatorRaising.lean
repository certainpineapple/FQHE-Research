import FQHEResearch.JainA01SpectatorAdjoint

open scoped BigOperators
namespace FQHEResearch.JainA01SpectatorRaising
open FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalHilbert

variable {N M : ℕ} {J : Type*} [Fintype J]

attribute [local instance] Classical.typeDecidableEq

def outsideLabels (e : Fin (N+1)≃Fin 6⊕J) : J ↪ Fin (N+1) where
  toFun j:=e.symm (Sum.inr j)
  inj' :=fun _ _ h=>Sum.inr.inj (e.symm.injective h)

def outsideSet (e : Fin (N+1)≃Fin 6⊕J) : Finset (Fin (N+1)) :=
  Finset.univ.map (outsideLabels e)

theorem cluster_outside_disjoint (e : Fin (N+1)≃Fin 6⊕J) :
    Disjoint (clusterSet e) (outsideSet e) := by
  apply Finset.disjoint_left.mpr
  intro i h1 h2
  obtain ⟨a,_,ha⟩:=Finset.mem_map.mp h1
  obtain ⟨b,_,hb⟩:=Finset.mem_map.mp h2
  exact Sum.noConfusion (e.symm.injective (ha.trans hb.symm))

theorem cluster_outside_union (e : Fin (N+1)≃Fin 6⊕J) :
    clusterSet e∪outsideSet e=Finset.univ := by
  ext i
  simp only [Finset.mem_union,Finset.mem_univ,iff_true]
  cases h:e i with
  | inl a=>
    apply Or.inl
    exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,e.symm_apply_eq.mpr h.symm⟩
  | inr b=>
    apply Or.inr
    exact Finset.mem_map.mpr ⟨b,Finset.mem_univ _,e.symm_apply_eq.mpr h.symm⟩

def sameOuterOutside (i : J) (v v' : J→Fin (M+1)) : Prop :=
  ∀ j,j≠i→v j=v' j

noncomputable def outerRaiseMatrix (v' v : J→Fin (M+1)) : ℂ := by
  classical
  exact ∑ i,if sameOuterOutside i v v' then raiseEntry M (v' i) (v i) else 0

theorem sameOutside_outer (e : Fin (N+1)≃Fin 6⊕J) (i : J)
    (u u' : Config 5 M) (v v' : J→Fin (M+1)) :
    sameOutside (outsideLabels e i) (mergeCfg e u v) (mergeCfg e u' v') ↔
      u=u' ∧ sameOuterOutside i v v' := by
  constructor
  · intro h
    constructor
    · funext j
      have hne : e.symm (Sum.inl j)≠outsideLabels e i := by
        intro hz
        have he:=e.symm.injective hz
        exact Sum.noConfusion he
      simpa [mergeCfg] using h (e.symm (Sum.inl j)) hne
    · intro j hj
      have hne : outsideLabels e j≠outsideLabels e i:=(outsideLabels e).injective.ne hj
      simpa [mergeCfg,outsideLabels] using h (outsideLabels e j) hne
  · rintro ⟨hu,hv⟩ j hj
    cases h:e j with
    | inl a=>simp [mergeCfg,h,hu]
    | inr a=>
      have ha : a≠i := by
        intro hae
        apply hj
        apply e.injective
        simpa [outsideLabels,h,hae]
      simpa [mergeCfg,h] using hv a ha

theorem outsideRaise_tensor (e : Fin (N+1)≃Fin 6⊕J)
    (u u' : Config 5 M) (v v' : J→Fin (M+1)) :
    raiseMatrix (outsideSet e) (mergeCfg e u' v') (mergeCfg e u v)=
      if u=u' then outerRaiseMatrix v' v else 0 := by
  classical
  unfold raiseMatrix outsideSet outerRaiseMatrix
  rw [Finset.sum_map]
  have h (i : J) :
      localRaise (outsideLabels e i) (mergeCfg e u' v') (mergeCfg e u v)=
        if u=u' then (if sameOuterOutside i v v' then raiseEntry M (v' i) (v i) else 0) else 0 := by
    unfold localRaise
    rw [sameOutside_outer]
    by_cases hu:u=u' <;> simp [hu,mergeCfg,outsideLabels]
  simp_rw [h]
  by_cases hu:u=u' <;> simp [hu]

theorem raiseFlux_split (e : Fin (N+1)≃Fin 6⊕J) (f : FluxSpace N M) :
    raiseFlux Finset.univ f=raiseFlux (clusterSet e) f+raiseFlux (outsideSet e) f := by
  apply coeffVector_injective
  funext b
  simp only [raiseFlux_coeff,map_add,Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have h : raiseMatrix Finset.univ b a=raiseMatrix (clusterSet e) b a+raiseMatrix (outsideSet e) b a := by
    unfold raiseMatrix
    rw [← Finset.sum_union (cluster_outside_disjoint e),cluster_outside_union]
  rw [h]
  ring

/-- Actual spectator raising mixes only the spectator tuples;
the local physical polynomial is otherwise untouched. -/
theorem spectatorExtract_outside_raise (e : Fin (N+1)≃Fin 6⊕J)
    (v : J→Fin (M+1)) (f : FluxSpace N M) :
    spectatorExtract e v (raiseFlux (outsideSet e) f)=
      ∑ w:J→Fin (M+1),outerRaiseMatrix v w•spectatorExtract e w f := by
  classical
  apply coeffVector_injective
  funext u
  simp only [spectatorExtract_coeff,raiseFlux_coeff,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← (configProductEquiv e).sum_comp,Fintype.sum_prod_type]
  simp only [configProductEquiv,Equiv.coe_fn_mk,outsideRaise_tensor]
  rw [Finset.sum_eq_single u]
  · simp
  · intro a _ ha
    simp [ha]
  · intro hu; exact False.elim (hu (Finset.mem_univ u))

/-- For the actual total singlet, local raising is the negative
of the explicitly calculated external raising mixing. -/
theorem local_raise_of_global_singlet (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1))
    (f : FluxSpace N M) (hR : raiseFlux Finset.univ f=0) :
    raiseFlux Finset.univ (spectatorExtract e v f)=
      -(∑ w:J→Fin (M+1),outerRaiseMatrix v w•spectatorExtract e w f) := by
  have h:=congrArg (spectatorExtract e v) hR
  change spectatorExtract e v (raiseFlux Finset.univ f)=spectatorExtract e v 0 at h
  rw [raiseFlux_split e,map_add,spectatorExtract_raise,spectatorExtract_outside_raise,map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem local_raiseH_of_global_singlet (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1))
    (f : FluxSpace N M) (hR : raiseFlux Finset.univ f=0) :
    transport (raiseFlux Finset.univ) (spectatorExtractH e v (physicalEquiv N M f))=
      -(∑ w:J→Fin (M+1),outerRaiseMatrix v w•spectatorExtractH e w (physicalEquiv N M f)) := by
  rw [spectatorExtractH_apply,transport_apply,local_raise_of_global_singlet e v f hR,map_neg,map_sum]
  simp only [map_smul,spectatorExtractH_apply]

end FQHEResearch.JainA01SpectatorRaising
