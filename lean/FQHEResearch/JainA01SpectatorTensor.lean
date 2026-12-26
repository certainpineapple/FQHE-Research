import FQHEResearch.JainA01PhysicalRiesz

open scoped BigOperators
namespace FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxHilbert
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA01PhysicalRiesz

variable {N M : ℕ} {J : Type*} [Fintype J]

def innerCfg (e : Fin (N+1)≃Fin 6⊕J) (a : Config N M) : Config 5 M :=
  fun i=>a (e.symm (Sum.inl i))
def outerCfg (e : Fin (N+1)≃Fin 6⊕J) (a : Config N M) : J→Fin (M+1) :=
  fun i=>a (e.symm (Sum.inr i))
def mergeCfg (e : Fin (N+1)≃Fin 6⊕J) (u : Config 5 M) (v : J→Fin (M+1)) : Config N M :=
  fun i=>Sum.elim u v (e i)

theorem inner_merge (e : Fin (N+1)≃Fin 6⊕J) (u : Config 5 M) (v : J→Fin (M+1)) :
    innerCfg e (mergeCfg e u v)=u := by
  funext i
  simp [innerCfg,mergeCfg]

theorem outer_merge (e : Fin (N+1)≃Fin 6⊕J) (u : Config 5 M) (v : J→Fin (M+1)) :
    outerCfg e (mergeCfg e u v)=v := by
  funext i
  simp [outerCfg,mergeCfg]

theorem merge_split (e : Fin (N+1)≃Fin 6⊕J) (a : Config N M) :
    mergeCfg e (innerCfg e a) (outerCfg e a)=a := by
  funext i
  cases h:e i with
  | inl j =>
    change Sum.elim (innerCfg e a) (outerCfg e a) (e i)=_
    rw [h]
    change a (e.symm (Sum.inl j))=a i
    rw [← h,Equiv.symm_apply_apply]
  | inr j =>
    change Sum.elim (innerCfg e a) (outerCfg e a) (e i)=_
    rw [h]
    change a (e.symm (Sum.inr j))=a i
    rw [← h,Equiv.symm_apply_apply]

theorem merge_eq_iff (e : Fin (N+1)≃Fin 6⊕J) (u : Config 5 M) (v : J→Fin (M+1))
    (a : Config N M) : a=mergeCfg e u v ↔ innerCfg e a=u ∧ outerCfg e a=v := by
  constructor
  · intro h
    rw [h,inner_merge,outer_merge]
    exact ⟨rfl,rfl⟩
  · rintro ⟨hu,hv⟩
    rw [← hu,← hv,merge_split]

noncomputable def spectatorWeight (v : J→Fin (M+1)) : ℂ :=
  ∏ j,orbitalWeight M (v j)

theorem spectatorWeight_ne (v : J→Fin (M+1)) : spectatorWeight v≠0 := by
  unfold spectatorWeight
  exact Finset.prod_ne_zero_iff.mpr (fun j _=>weight_ne_zero M (v j))

/-- The true sphere norm factors between six particles and
every spectator orbital, with no hidden normalization. -/
theorem configWeight_merge (e : Fin (N+1)≃Fin 6⊕J) (u : Config 5 M) (v : J→Fin (M+1)) :
    configWeight N M (mergeCfg e u v)=configWeight 5 M u*spectatorWeight v := by
  unfold configWeight spectatorWeight
  rw [← (e.symm).prod_comp,Fintype.prod_sum_type]
  simp [mergeCfg]

/-- Exact tensor embedding on the physical flux polynomials:
one spectator orbital tuple, ordinary local coefficients unchanged. -/
noncomputable def spectatorLift (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1)) :
    FluxSpace 5 M→ₗ[ℂ]FluxSpace N M where
  toFun f:=vectorPoly (fun a=>if outerCfg e a=v then coeffVector f (innerCfg e a) else 0)
  map_add' f g:=by
    apply coeffVector_injective
    funext a
    simp only [coeff_vectorPoly,map_add,Pi.add_apply]
    by_cases h:outerCfg e a=v <;> simp [h]
  map_smul' c f:=by
    apply coeffVector_injective
    funext a
    simp only [coeff_vectorPoly,map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    by_cases h:outerCfg e a=v <;> simp [h]

theorem spectatorLift_coeff (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1))
    (f : FluxSpace 5 M) (a : Config N M) :
    coeffVector (spectatorLift e v f) a=
      if outerCfg e a=v then coeffVector f (innerCfg e a) else 0 := by
  change coeffVector (vectorPoly _) a=_
  rw [coeff_vectorPoly]

noncomputable def spectatorLiftH (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1)) :
    H 5 M→ₗ[ℂ]H N M :=
  (physicalEquiv N M).toLinearMap.comp
    ((spectatorLift e v).comp (physicalEquiv 5 M).symm.toLinearMap)

theorem spectatorLiftH_apply (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1)) (f : FluxSpace 5 M) :
    spectatorLiftH e v (physicalEquiv 5 M f)=physicalEquiv N M (spectatorLift e v f) := by
  simp [spectatorLiftH]

theorem spectatorLiftH_coeff (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1))
    (x : H 5 M) (a : Config N M) :
    physicalCoeffL a (spectatorLiftH e v x)=
      if outerCfg e a=v then physicalCoeffL (innerCfg e a) x else 0 := by
  obtain ⟨f,rfl⟩:=(physicalEquiv 5 M).surjective x
  rw [spectatorLiftH_apply,coeffH_apply,spectatorLift_coeff,coeffH_apply]

theorem physicalCoeff_separates {x y : H N M}
    (h : ∀ a : Config N M,physicalCoeffL a x=physicalCoeffL a y) : x=y := by
  obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective x
  obtain ⟨g,rfl⟩:=(physicalEquiv N M).surjective y
  congr 1
  apply coeffVector_injective
  funext a
  simpa only [coeffH_apply] using h a

theorem coefficientRiesz_coeff {N M : ℕ} (a b : Config N M) :
    physicalCoeffL a (coefficientRiesz b)=if a=b then (configWeight N M b)⁻¹ else 0 := by
  rw [coefficientRiesz,coeffH_apply,coeff_vectorPoly]

/-- Every full labelled coefficient's physical Riesz vector is
literally the local six-particle coefficient Riesz tensor the
specified spectator monomial, with its inverse norm. This is
what makes the physical direction independent of spectators. -/
theorem coefficientRiesz_tensor (e : Fin (N+1)≃Fin 6⊕J) (u : Config 5 M) (v : J→Fin (M+1)) :
    coefficientRiesz (mergeCfg e u v)=
      (spectatorWeight v)⁻¹ • spectatorLiftH e v (coefficientRiesz u) := by
  apply physicalCoeff_separates
  intro a
  rw [coefficientRiesz_coeff,map_smul,smul_eq_mul,spectatorLiftH_coeff]
  by_cases h : a=mergeCfg e u v
  · subst a
    rw [inner_merge,outer_merge,if_pos rfl,if_pos rfl,coefficientRiesz_coeff,if_pos rfl,configWeight_merge,mul_inv]
    ring
  · rw [if_neg h]
    by_cases hv : outerCfg e a=v
    · have hu : innerCfg e a≠u:=fun hu=>h ((merge_eq_iff e u v a).mpr ⟨hu,hv⟩)
      rw [if_pos hv,coefficientRiesz_coeff,if_neg hu,mul_zero]
    · rw [if_neg hv,mul_zero]

end FQHEResearch.JainA01SpectatorTensor
