import FQHEResearch.StaticD01Positive

/-! The low sector K and its orthogonal complement. -/

namespace FQHEResearch.StaticD01
open LinearMap
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (K : Submodule ℂ E) (H : E →ₗ[ℂ] E)

def A : K →ₗ[ℂ] K :=
  K.orthogonalProjection.toLinearMap ∘ₗ H ∘ₗ K.subtype

def B : Kᗮ →ₗ[ℂ] K :=
  K.orthogonalProjection.toLinearMap ∘ₗ H ∘ₗ Kᗮ.subtype

def D : Kᗮ →ₗ[ℂ] Kᗮ :=
  Kᗮ.orthogonalProjection.toLinearMap ∘ₗ H ∘ₗ Kᗮ.subtype

def schur : K →ₗ[ℂ] K :=
  A K H - B K H ∘ₗ pinv (D K H) ∘ₗ adjoint (B K H)

def correction : K →ₗ[ℂ] Kᗮ := pinv (D K H) ∘ₗ adjoint (B K H)

def lift : K →ₗ[ℂ] E := K.subtype - Kᗮ.subtype ∘ₗ correction K H

theorem project_lift (x : K) : K.orthogonalProjection (lift K H x) = x := by
  change K.orthogonalProjection ((x : E) - (correction K H x : E)) = _
  rw [map_sub, Submodule.orthogonalProjection_mem_subspace_eq_self,
    Submodule.orthogonalProjection_eq_zero_iff.mpr (correction K H x).prop, sub_zero]

theorem D_energy (v : Kᗮ) : energy (D K H) v = energy H v :=
  congrArg Complex.re (Kᗮ.inner_orthogonalProjection_eq_of_mem_left v (H v))

variable {H} (h : Positive H)
include h

theorem D_positive : Positive (D K H) := by
  constructor
  · intro v w
    change @inner ℂ _ _ (Kᗮ.orthogonalProjection (H v)) w =
      @inner ℂ _ _ v (Kᗮ.orthogonalProjection (H w))
    rw [Submodule.inner_orthogonalProjection_eq_of_mem_right,
      Submodule.inner_orthogonalProjection_eq_of_mem_left, h.symm]
  · intro v
    rw [D_energy]
    exact h.nonneg v

theorem adjoint_B : adjoint (B K H) =
    Kᗮ.orthogonalProjection.toLinearMap ∘ₗ H ∘ₗ K.subtype := by
  symm
  apply (eq_adjoint_iff _ _).mpr
  intro x v
  change @inner ℂ _ _ (Kᗮ.orthogonalProjection (H x)) v =
    @inner ℂ _ _ x (K.orthogonalProjection (H v))
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_right,
    Submodule.inner_orthogonalProjection_eq_of_mem_left, h.symm]

theorem D_kernel {v : Kᗮ} (hv : D K H v = 0) : H v = 0 := by
  rw [← h.energy_zero, ← D_energy]
  exact ((D_positive K h).energy_zero v).mpr hv

theorem ker_D_le_ker_B : ker (D K H) ≤ ker (B K H) := by
  intro v hv
  change K.orthogonalProjection (H v) = 0
  rw [D_kernel K h hv, map_zero]

theorem adjoint_mem_range (x : K) : adjoint (B K H) x ∈ range (D K H) := by
  rw [symm_range (D_positive K h).symm, Submodule.mem_orthogonal]
  intro v hv
  rw [adjoint_inner_right, show B K H v = 0 from ker_D_le_ker_B K h hv, inner_zero_left]

theorem lift_equation (x : K) : H (lift K H x) = (schur K H x : E) := by
  have hl : Kᗮ.orthogonalProjection (H (lift K H x)) = 0 := by
    change Kᗮ.orthogonalProjection (H ((x : E) - (correction K H x : E))) = 0
    rw [map_sub, map_sub]
    change (Kᗮ.orthogonalProjection.toLinearMap ∘ₗ H ∘ₗ K.subtype) x -
      D K H (pinv (D K H) (adjoint (B K H) x)) = 0
    rw [← adjoint_B K h, apply_pinv_of_mem _ (adjoint_mem_range K h x), sub_self]
  have hm := Submodule.orthogonalProjection_eq_zero_iff.mp hl
  rw [Submodule.orthogonal_orthogonal] at hm
  have hp : K.orthogonalProjection (H (lift K H x)) = schur K H x := by
    change K.orthogonalProjection (H ((x : E) - (correction K H x : E))) = _
    rw [map_sub, map_sub]
    rfl
  rw [← hp, Submodule.orthogonalProjection_eq_self_iff.mpr hm]

end
end FQHEResearch.StaticD01
