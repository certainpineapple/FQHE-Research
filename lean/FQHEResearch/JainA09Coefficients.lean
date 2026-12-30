import FQHEResearch.JainA09Pole

/-! Paper I, §26. The coefficient metric is Euclidean. The
degree-t coefficient vector is padded to cap t even if the physical
flux is smaller, so the allowed space is never truncated first. -/

open MvPolynomial
namespace FQHEResearch.JainA09Coefficients
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA09Slice
open FQHEResearch.JainA09Pole

variable {k M t : ℕ}

noncomputable def raw (k t : ℕ) : P k →ₗ[ℂ] H k t :=
  (WithLp.linearEquiv 2 ℂ (Config k t → ℂ)).symm.toLinearMap.comp
    ({ toFun := fun f a => coeff (configExponent a) f
       map_add' := fun f g => by funext a; simp [coeff_add]
       map_smul' := fun r f => by funext a; simp [coeff_smul] } : P k →ₗ[ℂ] (Config k t → ℂ))

theorem raw_injective {f g : P k} (hf : f ∈ FluxSpace k t) (hg : g ∈ FluxSpace k t)
    (he : raw k t f = raw k t g) : f = g := by
  have h : coeffVector (⟨f,hf⟩ : FluxSpace k t) = coeffVector ⟨g,hg⟩ :=
    (WithLp.linearEquiv 2 ℂ (Config k t → ℂ)).symm.injective he
  exact congrArg Subtype.val (coeffVector_injective h)

theorem slice_bounded (f : P k) (t : ℕ) :
    slice Finset.univ t f ∈ FluxSpace k t := by
  intro i
  apply degreeOf_le_iff.mpr
  intro d hd
  have he := (slice_support (mem_support_iff.mp hd)).1
  rw [← he]
  exact Finset.single_le_sum (f:=fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

noncomputable def polynomial (k M : ℕ) : H k M →ₗ[ℂ] P k :=
  (FluxSpace k M).subtype.comp (physicalEquiv k M).symm.toLinearMap

theorem polynomial_apply (f : FluxSpace k M) :
    polynomial k M (physicalEquiv _ _ f) = f.val := by simp [polynomial]

noncomputable def reject (V : Submodule ℂ (H k t)) : H k t →ₗ[ℂ] H k t :=
  LinearMap.id - V.subtype.comp V.orthogonalProjection.toLinearMap

theorem reject_zero (V : Submodule ℂ (H k t)) (x : H k t) : reject V x = 0 ↔ x ∈ V := by
  change x - (V.orthogonalProjection x : H k t) = 0 ↔ x ∈ V
  rw [sub_eq_zero]
  constructor
  · intro h
    exact h.symm ▸ (V.orthogonalProjection x).prop
  · intro h
    exact congrArg Subtype.val (V.orthogonalProjection_mem_subspace_eq_self ⟨x,h⟩).symm

/-- Local test (1−P)R, from the physical metric to the labelled
coefficient metric on the common unconstrained polynomial space. -/
noncomputable def test (t : ℕ) (A : Submodule ℂ (P k)) : H k M →ₗ[ℂ] H k t :=
  (reject (A.map (raw k t))).comp ((raw k t).comp ((polynomial k M).comp (pole Finset.univ t)))

theorem test_zero (A : Submodule ℂ (P k)) (ha : A ≤ FluxSpace k t) (x : H k M) :
    test t A x = 0 ↔ polynomial k M (pole Finset.univ t x) ∈ A := by
  have hb : polynomial k M (pole Finset.univ t x) ∈ FluxSpace k t := by
    obtain ⟨f,rfl⟩ := (physicalEquiv k M).surjective x
    rw [pole,FQHEResearch.JainA02PhysicalHilbert.transport_apply,polynomial_apply]
    exact slice_bounded f.val t
  rw [test,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,reject_zero]
  constructor
  · rintro ⟨f,hf,he⟩
    exact (raw_injective (ha hf) hb he) ▸ hf
  · exact fun h => ⟨_,h,rfl⟩

end FQHEResearch.JainA09Coefficients
