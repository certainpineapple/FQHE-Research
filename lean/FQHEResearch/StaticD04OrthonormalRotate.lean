import FQHEResearch.StaticD04Ladder

/-! Arbitrary-particle orthonormal guiding-coordinate substitution.
The existing Fischer adjunction gives the isometry directly, with no
new Gaussian integral or four-particle restriction. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04 InnerProductSpace ComplexConjugate
noncomputable section

variable {s : ℕ}

def orthRotate (A : Fin s → Axis s) : P s →+* P s :=
  eval₂Hom C (fun i => linear (A i))

@[simp] theorem orthRotate_X (A : Fin s → Axis s) (i : Fin s) :
    orthRotate A (X i) = linear (A i) := eval₂Hom_X' _ _ _

@[simp] theorem orthRotate_C (A : Fin s → Axis s) (c : ℂ) :
    orthRotate A (C c) = C c := eval₂Hom_C _ _ _

private theorem orthRotate_constant (A : Fin s → Axis s) (f : P s) :
    constantCoeff (orthRotate A f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g ihf ihg => simp only [map_add,ihf,ihg]
  | mul_X f i ih => simp [linear]

theorem lower_orthRotate (A : Fin s → Axis s)
    (hA : ∀ i j : Fin s, dot (A i) (A j) = if i = j then 1 else 0)
    (i : Fin s) (f : P s) :
    lower (A i) (orthRotate A f) = orthRotate A (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [lower_apply]
  | add f g ihf ihg => simp only [map_add,ihf,ihg]
  | mul_X f j ih =>
    rw [map_mul,orthRotate_X,lower_mul,ih,lower_linear,hA]
    by_cases he : i = j
    · subst j
      simp [pderiv_mul,pderiv_X,Pi.single_apply]
      ac_rfl
    · simp [pderiv_mul,pderiv_X,Pi.single_apply,he,Ne.symm he]
      ac_rfl

private theorem fischer_inner_C (c : ℂ) (f : P s) :
    ⟪C c,f⟫_ℂ = star c * constantCoeff f := by
  change ⟪monomial 0 c,f⟫_ℂ = _
  rw [inner_monomial]
  simp [mass,← constantCoeff_eq]

theorem fischer_inner_orthRotate (A : Fin s → Axis s)
    (hA : ∀ i j : Fin s, dot (A i) (A j) = if i = j then 1 else 0)
    (f g : P s) :
    ⟪orthRotate A f,orthRotate A g⟫_ℂ = ⟪f,g⟫_ℂ := by
  induction f using MvPolynomial.induction_on generalizing g with
  | C c => rw [orthRotate_C,fischer_inner_C,fischer_inner_C,orthRotate_constant]
  | add f h ihf ihh => simp only [map_add,inner_add_left,ihf,ihh]
  | mul_X f i ih =>
    rw [map_mul,orthRotate_X,mul_comm (orthRotate A f) (linear (A i)),
      inner_linear,lower_orthRotate A hA,ih,mul_comm f (X i),inner_X]

theorem fischer_norm_orthRotate (A : Fin s → Axis s)
    (hA : ∀ i j : Fin s, dot (A i) (A j) = if i = j then 1 else 0)
    (f : P s) :
    ‖orthRotate A f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
    fischer_inner_orthRotate A hA]

end
end FQHEResearch.StaticD04
