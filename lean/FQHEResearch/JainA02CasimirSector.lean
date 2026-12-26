import Mathlib.Algebra.Module.Submodule.Basic
import FQHEResearch.JainA02LadderAlgebra

namespace FQHEResearch.JainA02CasimirSector
open FQHEResearch.JainA02LadderAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The physical four-times Casimir Z²+2Z+4LR, where Z is
twice the ordinary angular momentum z-generator. -/
noncomputable def casimir4 (R L Z : V→ₗ[ℂ]V) : V→ₗ[ℂ]V :=
  Z.comp Z+(2:ℂ)•Z+(4:ℂ)•L.comp R

theorem casimir_highest (R L Z : V→ₗ[ℂ]V) (v : V) (ell : ℂ)
    (hR : R v=0) (hZ : Z v=ell•v) :
    casimir4 R L Z v=(ell*(ell+2))•v := by
  unfold casimir4
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,hR,map_zero,smul_zero,add_zero]
  rw [hZ,map_smul,hZ,smul_smul,smul_smul,← add_smul]
  congr 1
  ring

/-- Every descendant in a multiplet has the exact same
Casimir eigenvalue, proven from actual ladder coefficients.
This includes arbitrary linear combinations within one
highest-weight multiplicity sector by linearity. -/
theorem casimir_descendant (R L Z : V→ₗ[ℂ]V) (h : LieLadder R L Z)
    (v : V) (ell : ℂ) (hR : R v=0) (hZ : Z v=ell•v) (r : ℕ) :
    casimir4 R L Z (descent L r v)=(ell*(ell+2))•descent L r v := by
  cases r with
  | zero=>exact casimir_highest R L Z v ell hR hZ
  | succ r=>
    unfold casimir4
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply]
    rw [descend_weight R L Z h v ell hZ (r+1),map_smul,
      descend_weight R L Z h v ell hZ (r+1),descend_raise R L Z h v ell hR hZ r,map_smul]
    change (ell-2*((r+1:ℕ):ℂ))•((ell-2*((r+1:ℕ):ℂ))•descent L (r+1) v)+
      (2:ℂ)•((ell-2*((r+1:ℕ):ℂ))•descent L (r+1) v)+
      (4:ℂ)•((((r:ℂ)+1)*(ell-(r:ℂ)))•descent L (r+1) v)=_
    rw [smul_smul,smul_smul,smul_smul,← add_smul,← add_smul]
    congr 1
    push_cast
    ring

theorem casimir_eigenvalues_distinct (j k : ℕ) (hne : j≠k) :
    (j:ℂ)*((j:ℂ)+2)≠(k:ℂ)*((k:ℂ)+2) := by
  intro he
  have h : ((j:ℂ)-(k:ℂ))*((j:ℂ)+(k:ℂ)+2)=0 := by linear_combination he
  have hpos : (j:ℂ)+(k:ℂ)+2≠0 := by exact_mod_cast (by omega : j+k+2≠0)
  have hz := (mul_eq_zero.mp h).resolve_right hpos
  exact hne (by exact_mod_cast sub_eq_zero.mp hz)

/-- Lagrange factor of a linear endomorphism: exact action
on one eigenvector, used to isolate angular weight and Casimir
sectors without relying on numerical spectral separation. -/
noncomputable def eigenFilter (A : V→ₗ[ℂ]V) (r : ℂ) : V→ₗ[ℂ]V := A-r•LinearMap.id

theorem eigenFilter_action (A : V→ₗ[ℂ]V) (r ell : ℂ) (v : V) (hv : A v=ell•v) :
    eigenFilter A r v=(ell-r)•v := by
  unfold eigenFilter
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,hv,sub_smul]

/-- If a subspace is invariant under the actual operator,
it is invariant under every eigenfilter product. -/
theorem eigenFilter_stable (A : V→ₗ[ℂ]V) (U : Submodule ℂ V)
    (hU : ∀ v∈U,A v∈U) (r : ℂ) (v : V) (hv : v∈U) :
    eigenFilter A r v∈U := by
  unfold eigenFilter
  exact U.sub_mem (hU v hv) (U.smul_mem r hv)

end FQHEResearch.JainA02CasimirSector
