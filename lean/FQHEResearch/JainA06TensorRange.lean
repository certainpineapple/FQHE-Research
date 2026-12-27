import FQHEResearch.JainA06Projector

/-! The range of the projector in §13 is exactly the span of local
descendants tensored with spectator orbitals, in the sphere metric. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02PhysicalAdjoint JainA02FluxHilbert
open JainA01SpectatorTensor (spectatorWeight spectatorWeight_ne)

variable {N k M : ℕ} {J : Type*} [Fintype J] (e : Fin (N+1) ≃ Fin (k+1) ⊕ J)

attribute [local instance] Classical.typeDecidableEq

noncomputable def tensorOrbital (v : J → Fin (M+1)) (x : H k M) : H N M :=
  physicalEquiv N M (vectorPoly fun a =>
    if outerCfg e a = v then coeffVector ((physicalEquiv k M).symm x) (innerCfg e a) else 0)

theorem merge_weight (u : Config k M) (v : J → Fin (M+1)) :
    configWeight N M (mergeCfg e u v) = configWeight k M u * spectatorWeight v := by
  unfold configWeight spectatorWeight
  rw [← e.symm.prod_comp,Fintype.prod_sum_type]
  simp [mergeCfg]

theorem tensorOrbital_inner (v : J → Fin (M+1)) (y : H k M) (x : H N M) :
    @inner ℂ _ _ (tensorOrbital e v y) x =
      spectatorWeight v * @inner ℂ _ _ y (sliceH e v x) := by
  obtain ⟨f,rfl⟩ := (physicalEquiv k M).surjective y
  obtain ⟨g,rfl⟩ := (physicalEquiv N M).surjective x
  rw [tensorOrbital,LinearEquiv.symm_apply_apply,sliceH_apply,physical_inner,physical_inner]
  unfold weightedInner
  rw [← (configProductEquiv e).sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [configProductEquiv,Equiv.coe_fn_mk,coeff_vectorPoly,inner_merge,outer_merge,
    merge_weight,slice_coeff]
  rw [Finset.sum_eq_single v]
  · simp only [if_pos rfl,if_true]
    ring
  · intro v' _ hv; simp [hv]
  · intro hv; exact False.elim (hv (Finset.mem_univ v))

noncomputable def tensorSpan (q : Direction k M) : Submodule ℂ (H N M) :=
  Submodule.span ℂ {x | ∃ (v : J → Fin (M+1)) (r : ℕ),
    x = tensorOrbital e v (descendant q r)}

theorem tensor_span_eq (q : Direction k M) : (passSpace e q)ᗮ = tensorSpan e q := by
  suffices h : passSpace e q = (tensorSpan e q)ᗮ by rw [h,Submodule.orthogonal_orthogonal]
  ext x
  simp only [passSpace,Submodule.mem_iInf,Submodule.mem_comap,excluded_orthogonal,forall_const]
  constructor
  · intro h
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,r,rfl⟩ := hy
      rw [tensorOrbital_inner,h v r,mul_zero]
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz => rw [inner_add_left,hy,hz,add_zero]
    | smul a y _ hy => rw [inner_smul_left,hy,mul_zero]
  · intro h v r
    have hm : tensorOrbital e v (descendant q r) ∈ tensorSpan e q :=
      Submodule.subset_span ⟨v,r,rfl⟩
    have hi := (Submodule.mem_orthogonal _ _).mp h _ hm
    rw [tensorOrbital_inner] at hi
    exact (mul_eq_zero.mp hi).resolve_left (spectatorWeight_ne v)

theorem projector_tensor (q : Direction k M) :
    projector e q = (tensorSpan e q).subtype.comp
      (tensorSpan e q).orthogonalProjection.toLinearMap := by
  exact congrArg (fun K : Submodule ℂ (H N M) =>
    K.subtype.comp K.orthogonalProjection.toLinearMap) (tensor_span_eq e q)

theorem six_subset_eq (p : ℕ) (S : Finset (Fin (N+1))) :
    onSubset (sixDirection p M) S = JainA01OriginalHamiltonian.QAt (M:=M) p S := by
  unfold onSubset JainA01OriginalHamiltonian.QAt
  by_cases h : S.card = 6
  · rw [dif_pos h,dif_pos h,projector_tensor]
    rfl
  · rw [dif_neg h,dif_neg h]


end FQHEResearch.JainA06
