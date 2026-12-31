import FQHEResearch.StaticD05Four

/-! Chain rule and functoriality of real linear substitutions in the
four guiding-center variables. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

abbrev Direction := Fin 4 → ℝ
abbrev Change := Fin 4 → Direction

def coordinate (v : Direction) : P 4 := ∑ j, C (v j : ℂ) * X j
def rotate (A : Change) : P 4 →+* P 4 := eval₂Hom C fun i => coordinate (A i)

@[simp] theorem rotate_X (A : Change) (i) : rotate A (X i) = coordinate (A i) :=
  eval₂Hom_X' _ _ _

@[simp] theorem rotate_C (A : Change) (z : ℂ) : rotate A (C z) = C z :=
  eval₂Hom_C _ _ _

theorem rotate_constant (A : Change) (f : P 4) :
    constantCoeff (rotate A f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]
  | mul_X f i _ => simp [coordinate]

theorem coordinate_deriv (v : Direction) (j : Fin 4) :
    pderiv j (coordinate v) = C (v j : ℂ) := by
  simp [coordinate,pderiv_C_mul,pderiv_X,Pi.single_apply]

theorem chain_rule (A : Change) (f : P 4) (j : Fin 4) :
    pderiv j (rotate A f) = ∑ i, C (A i j : ℂ) * rotate A (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ h k => simp only [map_add,h,k,mul_add,Finset.sum_add_distrib]
  | mul_X f i h =>
    rw [map_mul,pderiv_mul,h,rotate_X,coordinate_deriv]
    simp only [pderiv_mul,map_add,map_mul,rotate_X,mul_add,Finset.sum_add_distrib,
      ← mul_assoc,← Finset.sum_mul]
    simp [pderiv_X,Pi.single_apply,apply_ite,mul_comm]

def compose (A B : Change) : Change := fun i j => ∑ k, A i k * B k j

theorem coordinate_rotate (B : Change) (v : Direction) :
    rotate B (coordinate v) = coordinate (fun j => ∑ k, v k * B k j) := by
  simp only [coordinate,map_sum,map_mul,rotate_C,rotate_X,Finset.mul_sum,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem rotate_comp (A B : Change) (f : P 4) :
    rotate B (rotate A f) = rotate (compose A B) f := by
  have he : (rotate B).comp (rotate A) = rotate (compose A B) := by
    apply ringHom_ext
    · intro c; simp
    · intro i; simp only [RingHom.comp_apply,rotate_X,coordinate_rotate]; rfl
  exact DFunLike.congr_fun he f

end
end FQHEResearch.StaticD05.Four
