import FQHEResearch.JainA01OriginalEq30
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators
namespace FQHEResearch.JainA01Eq30Rank
open FQHEResearch.JainA01OriginalEq30
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainCuspSections
open FQHEResearch.JainCuspNormal
open Polynomial

noncomputable def evalTarget (k p : ℕ) : sectionSpace (k+3) ((k+4)/2)→ₗ[ℂ]ℂ where
  toFun f:=f.val.eval (physicalParameter (p-1))
  map_add' f g:=by exact eval_add
  map_smul' c f:=by
    change ((c • f.val).eval _) = c*f.val.eval _
    rw [Algebra.smul_def]
    change (C c*f.val).eval _=_
    rw [eval_mul,eval_C]

noncomputable def targetKerEquiv (k p : ℕ) : targetSpace k p≃ₗ[ℂ]LinearMap.ker (evalTarget k p) where
  toFun f:=⟨⟨f.val,f.prop.1⟩,f.prop.2⟩
  invFun f:=⟨f.val.val,⟨f.val.prop,f.prop⟩⟩
  left_inv f:=rfl
  right_inv f:=rfl
  map_add' f g:=rfl
  map_smul' c f:=rfl

theorem evalTarget_surjective (k p : ℕ) : Function.Surjective (evalTarget k p) := by
  let t:=physicalParameter (p-1)
  have ht : t≠0:=(target_parameter_nonzero p).1
  let f : sectionSpace (k+3) ((k+4)/2) := ⟨X^2,by
    change V (k+3) ((k+4)/2) (X^2)
    refine ⟨?_,?_⟩
    · rw [natDegree_X_pow]
      omega
    · norm_num [coeff_X_pow]⟩
  intro c
  refine ⟨(c/t^2)•f,?_⟩
  rw [map_smul]
  change (c/t^2)*(X^2:Polynomial ℂ).eval t=c
  rw [eval_pow,eval_X]
  field_simp [ht]

/-- Exact rank of the actual polynomial-section target
hyperplane, using proved Eq4 and W dimension d. -/
theorem targetSpace_finrank (k p : ℕ) (hp : 0<p) :
    Module.finrank ℂ (targetSpace k p)=(k+4)/2-1 := by
  let J:=(fluxCoeffEquiv (N k) (flux k p)).toLinearMap.comp (ZtoFlux k p)
  have hJ : Function.Injective J:=(fluxCoeffEquiv _ _).injective.comp (ZtoFlux_injective _ _)
  letI : FiniteDimensional ℂ (Z k p):=FiniteDimensional.of_injective J hJ
  letI : FiniteDimensional ℂ (Zpair k p):=FiniteDimensional.of_injective (ZpairEquiv k p).toLinearMap (ZpairEquiv _ _).injective
  have hZW:=W_le_Zpair k p hp
  let T : W k p→ₗ[ℂ]Zpair k p := (W k p).subtype.codRestrict _ (fun f=>hZW f.prop)
  have hT : Function.Injective T:=fun _ _ h=>Subtype.ext (congrArg (fun f : Zpair k p=>f.val) h)
  letI : FiniteDimensional ℂ (W k p):=FiniteDimensional.of_injective T hT
  let E:=original_Eq4_equiv k p hp
  letI : FiniteDimensional ℂ (sectionSpace (k+3) ((k+4)/2)) :=
    FiniteDimensional.of_injective E.symm.toLinearMap E.symm.injective
  have hD : Module.finrank ℂ (Module.Dual ℂ (W k p))=Module.finrank ℂ (W k p) := by
    exact Subspace.dual_finrank_eq
  have hd : Module.finrank ℂ (sectionSpace (k+3) ((k+4)/2))=(k+4)/2 := by
    rw [← E.finrank_eq]
    change Module.finrank ℂ (Module.Dual ℂ (W k p))=_
    rw [hD,(original_W_eq_Z k p hp).2.1]
  have hr : LinearMap.range (evalTarget k p)=⊤ :=
    LinearMap.range_eq_top.mpr (evalTarget_surjective k p)
  have h := LinearMap.finrank_range_add_finrank_ker (evalTarget k p)
  let Etop : (⊤ : Submodule ℂ ℂ)≃ₗ[ℂ]ℂ :=
    { toFun := Subtype.val
      invFun := fun x=>⟨x,Submodule.mem_top⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have htop : Module.finrank ℂ (⊤ : Submodule ℂ ℂ)=1 := by
    rw [Etop.finrank_eq,Module.finrank_self]
  rw [hr,htop,hd] at h
  rw [(targetKerEquiv k p).finrank_eq]
  omega

/-- Original actual rank d−1 (also d=2 six/eight particles). -/
theorem original_physical_rank (k p : ℕ) (hp : 0<p) :
    Module.finrank ℂ (physicalSectionSpan k p hp)=(k+4)/2-1 := by
  rw [original_Eq30 k p hp]
  exact targetSpace_finrank k p hp

end FQHEResearch.JainA01Eq30Rank
