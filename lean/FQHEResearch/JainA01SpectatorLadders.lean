import FQHEResearch.JainA01SpectatorTensor

open scoped BigOperators
namespace FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxHilbert
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02PhysicalRelative

variable {N M : ℕ} {J : Type*} [Fintype J]

def clusterLabels (e : Fin (N+1)≃Fin 6⊕J) : Fin 6 ↪ Fin (N+1) where
  toFun i:=e.symm (Sum.inl i)
  inj' :=fun _ _ h=>Sum.inl.inj (e.symm.injective h)

def clusterSet (e : Fin (N+1)≃Fin 6⊕J) : Finset (Fin (N+1)) :=
  Finset.univ.map (clusterLabels e)

theorem clusterSet_card (e : Fin (N+1)≃Fin 6⊕J) : (clusterSet e).card=6 := by
  simp [clusterSet]

def configProductEquiv (e : Fin (N+1)≃Fin 6⊕J) :
    (Config 5 M×(J→Fin (M+1)))≃Config N M where
  toFun z:=mergeCfg e z.1 z.2
  invFun a:=(innerCfg e a,outerCfg e a)
  left_inv z:=Prod.ext (inner_merge e _ _) (outer_merge e _ _)
  right_inv a:=merge_split e a

/-- For an actual single-coordinate ladder, all other inside
coordinates and the entire spectator tuple must agree. -/
theorem sameOutside_tensor (e : Fin (N+1)≃Fin 6⊕J) (i : Fin 6)
    (u u' : Config 5 M) (v v' : J→Fin (M+1)) :
    sameOutside (clusterLabels e i) (mergeCfg e u v) (mergeCfg e u' v') ↔
      sameOutside i u u'∧v=v' := by
  constructor
  · intro h
    constructor
    · intro j hj
      have hne : clusterLabels e j≠clusterLabels e i:=(clusterLabels e).injective.ne hj
      simpa [mergeCfg,clusterLabels] using h (clusterLabels e j) hne
    · funext j
      have hne : e.symm (Sum.inr j)≠clusterLabels e i := by
        intro hz
        have he:=e.symm.injective hz
        exact Sum.noConfusion he
      simpa [mergeCfg] using h (e.symm (Sum.inr j)) hne
  · rintro ⟨hu,hv⟩ j hj
    cases h:e j with
    | inl a =>
      have ha : a≠i := by
        intro hae
        apply hj
        apply e.injective
        simpa [clusterLabels,h,hae]
      simpa [mergeCfg,h] using hu a ha
    | inr a=>simp [mergeCfg,h,hv]

theorem localRaise_tensor (e : Fin (N+1)≃Fin 6⊕J) (i : Fin 6)
    (u u' : Config 5 M) (v v' : J→Fin (M+1)) :
    localRaise (clusterLabels e i) (mergeCfg e u' v') (mergeCfg e u v)=
      if v=v' then localRaise i u' u else 0 := by
  classical
  unfold localRaise
  rw [sameOutside_tensor]
  by_cases hv:v=v' <;> simp [hv,mergeCfg,clusterLabels]

theorem localLower_tensor (e : Fin (N+1)≃Fin 6⊕J) (i : Fin 6)
    (u u' : Config 5 M) (v v' : J→Fin (M+1)) :
    localLower (clusterLabels e i) (mergeCfg e u' v') (mergeCfg e u v)=
      if v=v' then localLower i u' u else 0 := by
  classical
  unfold localLower
  rw [sameOutside_tensor]
  by_cases hv:v=v' <;> simp [hv,mergeCfg,clusterLabels]

theorem raiseMatrix_tensor (e : Fin (N+1)≃Fin 6⊕J)
    (u u' : Config 5 M) (v v' : J→Fin (M+1)) :
    raiseMatrix (clusterSet e) (mergeCfg e u' v') (mergeCfg e u v)=
      if v=v' then raiseMatrix Finset.univ u' u else 0 := by
  classical
  unfold raiseMatrix clusterSet
  rw [Finset.sum_map]
  simp_rw [localRaise_tensor]
  by_cases h:v=v' <;> simp [h]

theorem lowerMatrix_tensor (e : Fin (N+1)≃Fin 6⊕J)
    (u u' : Config 5 M) (v v' : J→Fin (M+1)) :
    lowerMatrix (clusterSet e) (mergeCfg e u' v') (mergeCfg e u v)=
      if v=v' then lowerMatrix Finset.univ u' u else 0 := by
  classical
  unfold lowerMatrix clusterSet
  rw [Finset.sum_map]
  simp_rw [localLower_tensor]
  by_cases h:v=v' <;> simp [h]

theorem configTwiceZ_tensor (e : Fin (N+1)≃Fin 6⊕J) (u : Config 5 M) (v : J→Fin (M+1)) :
    configTwiceZ (clusterSet e) (mergeCfg e u v)=configTwiceZ Finset.univ u := by
  unfold configTwiceZ configDeficit
  rw [clusterSet_card]
  unfold clusterSet
  rw [Finset.sum_map]
  simp [mergeCfg,clusterLabels]

/-- Exact coefficient extraction at one full spectator tuple. -/
noncomputable def spectatorExtract (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1)) :
    FluxSpace N M→ₗ[ℂ]FluxSpace 5 M where
  toFun f:=vectorPoly (fun u=>coeffVector f (mergeCfg e u v))
  map_add' f g:=by
    apply coeffVector_injective
    funext a
    simp only [coeff_vectorPoly,map_add,Pi.add_apply]
  map_smul' c f:=by
    apply coeffVector_injective
    funext a
    simp only [coeff_vectorPoly,map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]

theorem spectatorExtract_coeff (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1))
    (f : FluxSpace N M) (u : Config 5 M) :
    coeffVector (spectatorExtract e v f) u=coeffVector f (mergeCfg e u v) := by
  change coeffVector (vectorPoly _) u=_
  rw [coeff_vectorPoly]

theorem spectatorExtract_raise (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1)) (f : FluxSpace N M) :
    spectatorExtract e v (raiseFlux (clusterSet e) f)=raiseFlux Finset.univ (spectatorExtract e v f) := by
  classical
  apply coeffVector_injective
  funext u
  rw [spectatorExtract_coeff,raiseFlux_coeff,raiseFlux_coeff]
  rw [← (configProductEquiv e).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [configProductEquiv,Equiv.coe_fn_mk,raiseMatrix_tensor,spectatorExtract_coeff]
  rw [Finset.sum_eq_single v]
  · simp
  · intro v' _ hv; simp [hv]
  · intro hv; exact False.elim (hv (Finset.mem_univ v))

theorem spectatorExtract_lower (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1)) (f : FluxSpace N M) :
    spectatorExtract e v (lowerFlux (clusterSet e) f)=lowerFlux Finset.univ (spectatorExtract e v f) := by
  classical
  apply coeffVector_injective
  funext u
  rw [spectatorExtract_coeff,lowerFlux_coeff,lowerFlux_coeff]
  rw [← (configProductEquiv e).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [configProductEquiv,Equiv.coe_fn_mk,lowerMatrix_tensor,spectatorExtract_coeff]
  rw [Finset.sum_eq_single v]
  · simp
  · intro v' _ hv; simp [hv]
  · intro hv; exact False.elim (hv (Finset.mem_univ v))

theorem spectatorExtract_z (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1)) (f : FluxSpace N M) :
    spectatorExtract e v (zFlux (clusterSet e) f)=zFlux Finset.univ (spectatorExtract e v f) := by
  apply coeffVector_injective
  funext u
  rw [spectatorExtract_coeff,zFlux_coeff,zFlux_coeff,configTwiceZ_tensor,spectatorExtract_coeff]

noncomputable def spectatorExtractH (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1)) :
    H N M→ₗ[ℂ]H 5 M :=
  (physicalEquiv 5 M).toLinearMap.comp
    ((spectatorExtract e v).comp (physicalEquiv N M).symm.toLinearMap)

theorem spectatorExtractH_apply (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1)) (f : FluxSpace N M) :
    spectatorExtractH e v (physicalEquiv N M f)=physicalEquiv 5 M (spectatorExtract e v f) := by
  simp [spectatorExtractH]

theorem spectatorExtract_descend (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1))
    (f : FluxSpace N M) (r : ℕ) :
    spectatorExtract e v (descent (lowerFlux (clusterSet e)) r f)=
      descent (lowerFlux Finset.univ) r (spectatorExtract e v f) := by
  induction r with
  | zero=>rfl
  | succ r ih=>rw [descent,spectatorExtract_lower,ih,descent]

/-- Actual angular support also restricts tensorwise. No low
cluster channel means every local spectator slice has no low
channel in the same six-body physical inner product. -/
theorem spectatorExtract_high (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1))
    (c : ℕ) (x : H N M) (hx : x∈highRelativeSpan (clusterSet e) c) :
    spectatorExtractH e v x∈highRelativeSpan Finset.univ c := by
  induction hx using Submodule.span_induction with
  | mem w hw=>
    obtain ⟨f,m,r,hm,hR,hZ,rfl⟩:=hw
    rw [spectatorExtractH_apply,spectatorExtract_descend]
    apply Submodule.subset_span
    refine ⟨spectatorExtract e v f,m,r,hm,?_,?_,rfl⟩
    · rw [← spectatorExtract_raise,hR,map_zero]
    · rw [← spectatorExtract_z,hZ,map_smul]
      have he : weightAt M (clusterSet e) m=weightAt M (Finset.univ : Finset (Fin 6)) m := by
        unfold weightAt
        rw [clusterSet_card]
        simp
      rw [he]
  | zero=>rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy hx' hy'=>rw [map_add]; exact Submodule.add_mem _ hx' hy'
  | smul a x hx hx'=>rw [map_smul]; exact Submodule.smul_mem _ _ hx'

end FQHEResearch.JainA01SpectatorLadders
