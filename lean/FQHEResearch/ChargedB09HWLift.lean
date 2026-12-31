import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Highest-weight lift across a finite-dimensional equivariant
linear map. The kernel's invariant orthogonal complement supplies an
actual preimage killed by the source raising action. This is the
abstract semisimplicity step, not an assumption of the B09 counts. -/
namespace FQHEResearch.ChargedB09

open scoped InnerProductSpace
open Complex

theorem equivariant_peak_lift
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (F : V →ₗ[ℂ] W) (A B : V →ₗ[ℂ] V) (C D : W →ₗ[ℂ] W)
    (hA : ∀ x, F (A x) = C (F x)) (hB : ∀ x, F (B x) = D (F x))
    (hAdj : ∀ x y : V, ⟪x,A y⟫_ℂ = ⟪B x,y⟫_ℂ)
    (y : W) (hy : y ∈ LinearMap.range F) (hC : C y = 0) :
    ∃ x : V, F x = y ∧ A x = 0 := by
  obtain ⟨z,hz⟩ := hy
  let K := LinearMap.ker F
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  obtain ⟨u,hu,x,hx,he⟩ := Submodule.exists_add_mem_mem_orthogonal K z
  have hu' : F u = 0 := hu
  have hFx : F x = y := by
    rw [he,map_add,hu',zero_add] at hz
    exact hz
  have hxK : A x ∈ K := by
    change F (A x) = 0
    rw [hA,hFx,hC]
  have hxO : A x ∈ Kᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    rw [hAdj]
    apply (Submodule.mem_orthogonal _ _).mp hx
    change F (B v) = 0
    have hv' : F v = 0 := hv
    rw [hB,hv',map_zero]
  refine ⟨x,hFx,?_⟩
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hxO _ hxK)

end FQHEResearch.ChargedB09
