import FQHEResearch.JainA02FirstPairResidual
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

open MvPolynomial
namespace FQHEResearch.JainA02LinearDivision

variable {I : Type*} [DecidableEq I]

/-- Range of multiplication by fixed common Eq14 factor,
as an actual complex-linear subspace. -/
noncomputable def Divisible (G : MvPolynomial I ℂ) : Submodule ℂ (MvPolynomial I ℂ) where
  carrier := {F | G∣F}
  zero_mem' := dvd_zero G
  add_mem' := by intro F H hF hH; exact dvd_add hF hH
  smul_mem' := by
    intro c F hF
    change G∣c • F
    rw [Algebra.smul_def]
    change G∣MvPolynomial.C c*F
    rw [mul_comm]
    exact dvd_mul_of_dvd_left hF _

noncomputable def quotient (G : MvPolynomial I ℂ) (F : Divisible G) : MvPolynomial I ℂ :=
  Classical.choose F.prop

theorem quotient_spec (G : MvPolynomial I ℂ) (F : Divisible G) :
    F.val=G*quotient G F := Classical.choose_spec F.prop

/-- Division by an actual fixed nonzero multivariate factor is
linear on its range. No division by variable-dependent factor
outside its range or nonlinear choice of quotient. -/
noncomputable def quotientLinear [NoZeroDivisors (MvPolynomial I ℂ)]
    (G : MvPolynomial I ℂ) (hG : G≠0) :
    Divisible G→ₗ[ℂ]MvPolynomial I ℂ where
  toFun := quotient G
  map_add' := by
    intro F H
    apply mul_left_cancel₀ hG
    rw [← quotient_spec G (F+H),mul_add,← quotient_spec G F,← quotient_spec G H]
    rfl
  map_smul' := by
    intro r F
    apply mul_left_cancel₀ hG
    rw [← quotient_spec G (r•F),mul_smul_comm,← quotient_spec G F]
    rfl

/-- Extend the actual quotient linear map to the whole
polynomial space via an arbitrary linear complement of its
range. Extension values are never used outside the true
divisible range for a detecting maximal layer. -/
theorem exists_linear_division [NoZeroDivisors (MvPolynomial I ℂ)]
    (G : MvPolynomial I ℂ) (hG : G≠0) :
    ∃ D : MvPolynomial I ℂ→ₗ[ℂ]MvPolynomial I ℂ,∀ T,D (G*T)=T := by
  classical
  let U := Divisible G
  obtain ⟨V,hV⟩ := Submodule.exists_isCompl U
  let proj : MvPolynomial I ℂ→ₗ[ℂ]U := Submodule.linearProjOfIsCompl U V hV
  let D := (quotientLinear G hG).comp proj
  refine ⟨D,?_⟩
  intro T
  let F : U := ⟨G*T,dvd_mul_right _ _⟩
  have hp : proj (G*T)=F := by
    change Submodule.linearProjOfIsCompl U V hV F.val=F
    exact Submodule.linearProjOfIsCompl_apply_left hV F
  change quotient G (proj (G*T))=T
  rw [hp]
  apply mul_left_cancel₀ hG
  rw [← quotient_spec]

end FQHEResearch.JainA02LinearDivision
