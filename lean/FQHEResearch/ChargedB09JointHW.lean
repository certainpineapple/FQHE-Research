import FQHEResearch.ChargedB09HWLift

namespace FQHEResearch.ChargedB09
open scoped InnerProductSpace

/-- A single actual lift to the invariant kernel complement can be
chosen to satisfy both highest-weight and fixed-degree conditions.
This is stronger than two separate surjectivity statements. -/
theorem equivariant_joint_peak_lift
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (F : V →ₗ[ℂ] W) (A B H : V →ₗ[ℂ] V) (C D Z : W →ₗ[ℂ] W)
    (hA : ∀ x, F (A x) = C (F x)) (hB : ∀ x, F (B x) = D (F x))
    (hH : ∀ x, F (H x) = Z (F x))
    (hAdj : ∀ x y : V, ⟪x,A y⟫_ℂ = ⟪B x,y⟫_ℂ)
    (hSelf : ∀ x y : V, ⟪x,H y⟫_ℂ = ⟪H x,y⟫_ℂ)
    (y : W) (d : ℂ) (hy : y ∈ LinearMap.range F) (hC : C y = 0)
    (hZ : Z y = d • y) :
    ∃ x : V, F x = y ∧ A x = 0 ∧ H x = d • x := by
  obtain ⟨z,hz⟩ := hy
  let K := LinearMap.ker F
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  obtain ⟨u,hu,x,hx,he⟩ := Submodule.exists_add_mem_mem_orthogonal K z
  have hu' : F u = 0 := hu
  have hFx : F x = y := by rw [he,map_add,hu',zero_add] at hz; exact hz
  have hAK : A x ∈ K := by
    change F (A x) = 0
    rw [hA,hFx,hC]
  have hAO : A x ∈ Kᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    rw [hAdj]
    apply (Submodule.mem_orthogonal _ _).mp hx
    change F (B v) = 0
    have hv' : F v = 0 := hv
    rw [hB,hv',map_zero]
  have hHK : H x-d•x ∈ K := by
    change F (H x-d•x) = 0
    rw [map_sub,map_smul,hH,hFx,hZ,sub_self]
  have hHO : H x ∈ Kᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    rw [hSelf]
    apply (Submodule.mem_orthogonal _ _).mp hx
    change F (H v) = 0
    have hv' : F v = 0 := hv
    rw [hH,hv',map_zero]
  have hHO' := (Kᗮ).sub_mem hHO ((Kᗮ).smul_mem d hx)
  have hzero : H x-d•x = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hHO' _ hHK)
  exact ⟨x,hFx,inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hAO _ hAK),
    sub_eq_zero.mp hzero⟩

end FQHEResearch.ChargedB09
