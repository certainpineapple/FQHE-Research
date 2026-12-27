import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Orthogonal generalized inverses, including singular and zero blocks. -/

namespace FQHEResearch.StaticD01
open LinearMap
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (D : E →ₗ[ℂ] E)

private def sectionMap : range D →ₗ[ℂ] E :=
  (D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict).choose

omit [FiniteDimensional ℂ E] in
private theorem sectionMap_spec (z : range D) : D (sectionMap D z) = z := by
  have h := (D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict).choose_spec
  exact congrArg Subtype.val (LinearMap.congr_fun h z)

/-- Solve on the range, discarding both the residual and the null component. -/
def pinv : E →ₗ[ℂ] E :=
  (ker D)ᗮ.subtype ∘ₗ (ker D)ᗮ.orthogonalProjection.toLinearMap ∘ₗ
    sectionMap D ∘ₗ (range D).orthogonalProjection.toLinearMap

theorem pinv_mem (x : E) : pinv D x ∈ (ker D)ᗮ :=
  Subtype.coe_prop ((ker D)ᗮ.orthogonalProjection
    (sectionMap D ((range D).orthogonalProjection x)))

theorem apply_pinv (x : E) : D (pinv D x) = (range D).orthogonalProjection x := by
  let y := sectionMap D ((range D).orthogonalProjection x)
  change D ((ker D)ᗮ.orthogonalProjection y) = _
  rw [Submodule.orthogonalProjection_orthogonal_val, map_sub,
    show D ((ker D).orthogonalProjection y) = 0 from ((ker D).orthogonalProjection y).prop,
    sub_zero]
  exact sectionMap_spec D _

theorem apply_pinv_of_mem {x : E} (hx : x ∈ range D) : D (pinv D x) = x := by
  rw [apply_pinv]
  exact Submodule.orthogonalProjection_eq_self_iff.mpr hx

theorem pinv_apply (x : E) : pinv D (D x) = (ker D)ᗮ.orthogonalProjection x := by
  apply Eq.symm
  apply Submodule.eq_orthogonalProjection_of_mem_orthogonal (pinv_mem D _)
  rw [Submodule.orthogonal_orthogonal, mem_ker, map_sub,
    apply_pinv_of_mem D (mem_range_self D x), sub_self]

/-- The four Moore–Penrose identities. -/
theorem penrose_equations :
    D ∘ₗ pinv D ∘ₗ D = D ∧ pinv D ∘ₗ D ∘ₗ pinv D = pinv D ∧
    (D ∘ₗ pinv D).IsSymmetric ∧ (pinv D ∘ₗ D).IsSymmetric := by
  refine ⟨LinearMap.ext fun x => apply_pinv_of_mem D (mem_range_self D x), ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    change pinv D (D (pinv D x)) = _
    rw [pinv_apply]
    exact Submodule.orthogonalProjection_eq_self_iff.mpr (pinv_mem D x)
  · intro x y
    simp only [comp_apply, apply_pinv]
    exact (range D).inner_orthogonalProjection_left_eq_right x y
  · intro x y
    simp only [comp_apply, pinv_apply]
    exact (ker D)ᗮ.inner_orthogonalProjection_left_eq_right x y

end
end FQHEResearch.StaticD01
