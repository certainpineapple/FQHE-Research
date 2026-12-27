import FQHEResearch.JainA05Uniform
import FQHEResearch.JainA06TensorRange

/-! Paper I, §8. Orthogonal projection onto a space invariant under
the two adjoint ladders is a rotational scalar in the flux coordinates. -/

namespace FQHEResearch.JainA05Rotation
open JainA02PhysicalHilbert JainA02FluxBasis JainA02FluxOperators
open JainA02UnitaryHighestSpan JainA05Cutoff JainA10Separation

variable {n k M : ℕ}

noncomputable def project (U : Submodule ℂ (H n M)) : SphereOp n M :=
  U.subtype.comp U.orthogonalProjection.toLinearMap

theorem commute (U : Submodule ℂ (H n M)) (V : Submodule ℂ (H k M))
    (A : H n M →ₗ[ℂ] H k M) (h : ∀ x ∈ U, A x ∈ V)
    (ho : ∀ x ∈ Uᗮ, A x ∈ Vᗮ) (x : H n M) :
    project V (A x) = A (project U x) := by
  apply Submodule.eq_orthogonalProjection_of_mem_orthogonal
  · exact h _ (U.orthogonalProjection x).prop
  · rw [← map_sub]
    exact ho _ (U.sub_orthogonalProjection_mem_orthogonal x)

theorem stable_orth (U : Submodule ℂ (H n M)) (R L : SphereOp n M)
    (ha : ∀ x y, @inner ℂ _ _ x (R y) = @inner ℂ _ _ (L x) y)
    (hl : Stable L U) : Stable R Uᗮ := by
  intro y hy
  apply (Submodule.mem_orthogonal _ _).mpr
  intro x hx
  rw [ha]
  exact (Submodule.mem_orthogonal _ _).mp hy _ (hl x hx)

noncomputable def pull (A : SphereOp n M) : Operator n M :=
  (physicalEquiv n M).symm.toLinearMap.comp (A.comp (physicalEquiv n M).toLinearMap)

theorem phys_pull (A : SphereOp n M) (x : FluxSpace n M) :
    physicalEquiv n M (pull A x) = A (physicalEquiv n M x) :=
  (physicalEquiv n M).apply_symm_apply _

theorem transport_pull (A : SphereOp n M) : transport (pull A) = A := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (physicalEquiv n M).surjective x
  rw [transport_apply,phys_pull]

theorem rotation (U : Submodule ℂ (H n M))
    (hr : Stable (transport (raiseFlux Finset.univ)) U)
    (hl : Stable (transport (lowerFlux Finset.univ)) U) (a : ℂ) :
    Rotational (pull (a • project U)) := by
  constructor
  · intro v
    apply (physicalEquiv n M).injective
    rw [phys_pull,← transport_apply,← transport_apply,phys_pull,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul,commute U U _ hr
        (stable_orth U _ _ (transport_raise_adjoint _) hl)]
  · intro v
    apply (physicalEquiv n M).injective
    rw [phys_pull,← transport_apply,← transport_apply,phys_pull,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul,commute U U _ hl
        (stable_orth U _ _ (transport_lower_adjoint _) hr)]

end FQHEResearch.JainA05Rotation
