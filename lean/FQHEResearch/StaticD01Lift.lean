import FQHEResearch.StaticD01Minimum

/-! All minimizers and the distinguished lift of least norm. -/

namespace FQHEResearch.StaticD01
open LinearMap
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (K : Submodule ℂ E) {H : E →ₗ[ℂ] E}
variable (h : Positive H)
include h

theorem minimizer_iff {x : K} {y : E} (hy : K.orthogonalProjection y = x) :
    energy H y = energy (schur K H) x ↔ H (y - lift K H x) = 0 := by
  rw [square K h hy, add_eq_left, h.energy_zero]

theorem minimizer_norm {x : K} {y : E} (hy : K.orthogonalProjection y = x)
    (he : energy H y = energy (schur K H) x) :
    ‖y‖ ^ 2 = ‖lift K H x‖ ^ 2 + ‖y - lift K H x‖ ^ 2 := by
  let z : Kᗮ := ⟨y - lift K H x, fiber_sub K H hy⟩
  have hz : z ∈ ker (D K H) := by
    change Kᗮ.orthogonalProjection (H (y - lift K H x)) = 0
    rw [(minimizer_iff K h hy).mp he, map_zero]
  have ho : @inner ℂ _ _ (lift K H x) (z : E) = 0 := by
    change @inner ℂ _ _ ((x : E) - (correction K H x : E)) (z : E) = 0
    rw [inner_sub_left, (Submodule.mem_orthogonal K _).mp z.prop _ x.prop, zero_sub,
      neg_eq_zero]
    exact (Submodule.mem_orthogonal' _ _).mp (pinv_mem (D K H) (adjoint (B K H) x)) z hz
  conv_lhs => rw [show y = lift K H x + (z : E) by exact (add_sub_cancel _ _).symm]
  simp only [pow_two]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho

theorem unique_least_norm {x : K} {y : E} (hy : K.orthogonalProjection y = x)
    (he : energy H y = energy (schur K H) x) :
    ‖lift K H x‖ ≤ ‖y‖ ∧ (‖lift K H x‖ = ‖y‖ ↔ y = lift K H x) := by
  have e := minimizer_norm K h hy he
  refine ⟨?_, fun hn => ?_, fun hxy => by rw [hxy]⟩
  · nlinarith [sq_nonneg ‖y - lift K H x‖, norm_nonneg y]
  · rw [hn, eq_comm, add_eq_left] at e
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero e))

theorem schur_bounds (x : K) :
    0 ≤ energy (schur K H) x ∧ energy (schur K H) x ≤ energy (A K H) x := by
  refine ⟨(schur_positive K h).nonneg _, (static_minimum K h x).2 ?_⟩
  exact ⟨x, Submodule.orthogonalProjection_mem_subspace_eq_self x,
    congrArg Complex.re (K.inner_orthogonalProjection_eq_of_mem_left x (H x)).symm⟩

theorem strongest_bound (T : K →ₗ[ℂ] K) :
    (∀ y : E, energy T (K.orthogonalProjection y) ≤ energy H y) ↔
      ∀ x : K, energy T x ≤ energy (schur K H) x := by
  constructor
  · intro ht x
    rw [schur_eq K h]
    simpa only [project_lift] using ht (lift K H x)
  · intro ht y
    exact (ht _).trans ((static_minimum K h _).2 ⟨y, rfl, rfl⟩)

end
end FQHEResearch.StaticD01
