import FQHEResearch.StaticD01Blocks

/-! Static elimination in a fixed orthogonal fiber, without normalizing the lift. -/

namespace FQHEResearch.StaticD01
open LinearMap
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (K : Submodule ℂ E) (H : E →ₗ[ℂ] E)

theorem fiber_sub {y : E} {x : K} (hy : K.orthogonalProjection y = x) :
    y - lift K H x ∈ Kᗮ := by
  rw [← Submodule.orthogonalProjection_eq_zero_iff, map_sub, hy, project_lift, sub_self]

variable {H} (h : Positive H)
include h

theorem lift_inner (x y : K) :
    @inner ℂ _ _ (lift K H x) (H (lift K H y)) = @inner ℂ _ _ x (schur K H y) := by
  rw [lift_equation K h, ← K.inner_orthogonalProjection_eq_of_mem_right,
    project_lift]

theorem schur_eq (x : K) : energy (schur K H) x = energy H (lift K H x) :=
  congrArg Complex.re (lift_inner K h x x).symm

theorem schur_gram : schur K H = adjoint (lift K H) ∘ₗ H ∘ₗ lift K H := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [comp_apply, comp_apply, adjoint_inner_right, lift_inner K h]

theorem schur_positive : Positive (schur K H) := by
  constructor
  · intro x y
    rw [schur_gram K h, comp_apply, comp_apply, comp_apply, comp_apply,
      adjoint_inner_left, adjoint_inner_right, h.symm]
  · intro x
    rw [schur_eq K h]
    exact h.nonneg _

theorem square {y : E} {x : K} (hy : K.orthogonalProjection y = x) :
    energy H y = energy (schur K H) x + energy H (y - lift K H x) := by
  let z := y - lift K H x
  have hz : z ∈ Kᗮ := fiber_sub K H hy
  have h₁ : @inner ℂ _ _ (lift K H x) (H z) = 0 := by
    rw [← h.symm, lift_equation K h]
    exact (Submodule.mem_orthogonal _ _).mp hz _ (schur K H x).prop
  have h₂ : @inner ℂ _ _ z (H (lift K H x)) = 0 := by
    rw [lift_equation K h]
    exact (Submodule.mem_orthogonal' _ _).mp hz _ (schur K H x).prop
  conv_lhs => rw [show y = lift K H x + z by exact (add_sub_cancel _ _).symm]
  rw [schur_eq K h]
  unfold energy
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h₁, h₂,
    add_zero, zero_add, Complex.add_re]

/-- D.3 with remainder measured by the high block D. -/
theorem complete_square (x : K) (q : Kᗮ) :
    energy H ((x : E) + q) =
      energy (schur K H) x + energy (D K H) (q + correction K H x) := by
  have hy : K.orthogonalProjection ((x : E) + q) = x := by
    rw [map_add, Submodule.orthogonalProjection_mem_subspace_eq_self,
      Submodule.orthogonalProjection_eq_zero_iff.mpr q.prop, add_zero]
  rw [square K h hy, D_energy]
  change _ + energy H ((x : E) + q - (x - (correction K H x : E) : E)) =
    _ + energy H ((q : E) + correction K H x)
  congr 2
  abel

theorem static_minimum (x : K) :
    IsLeast {r : ℝ | ∃ y : E, K.orthogonalProjection y = x ∧ energy H y = r}
      (energy (schur K H) x) := by
  refine ⟨⟨lift K H x, project_lift K H x, (schur_eq K h x).symm⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [square K h hy]
  exact le_add_of_nonneg_right (h.nonneg _)

theorem schur_kernel :
    ker (schur K H) = (ker H).map K.orthogonalProjection.toLinearMap := by
  ext x
  constructor
  · intro hx
    refine ⟨lift K H x, ?_, project_lift K H x⟩
    change H (lift K H x) = 0
    rw [lift_equation K h, mem_ker.mp hx, Submodule.coe_zero]
  · rintro ⟨y, hy, rfl⟩
    rw [mem_ker, ← (schur_positive K h).energy_zero]
    apply le_antisymm _ ((schur_positive K h).nonneg _)
    rw [← (h.energy_zero y).mpr (mem_ker.mp hy)]
    exact (static_minimum K h _).2 ⟨y, rfl, rfl⟩

end
end FQHEResearch.StaticD01
