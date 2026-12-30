import FQHEResearch.StaticD02Multiply
import Mathlib.Tactic.FinCases

/-! Anti-spinor components of a two-level tensor. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

abbrev component (T : Table n m) (β : Color n) := chargedComponentMvPolynomial T β

def pick (β : Color n) (k : Fin 2) (i : Fin n) : ℂ := if k = β i then 1 else 0

theorem eval_component (T : Table n m) (β : Color n) (z : Fin n → ℂ) :
    MvPolynomial.eval z (component T β) =
      expand m 1 z (pick β 0) (pick β 1) T := by
  rw [chargedComponentMvPolynomial_eval, chargedTensorTransform_explicit]
  change _ = ∑ r, T r * ∏ i, orbital ((1 : Fin n → ℂ) i) (z i) (pick β 0 i) (pick β 1 i) (r i)
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [orbital, _root_.id, chargedEvalCovector, pick, Pi.one_apply, one_pow, one_mul]
  generalize (r i).1 = b
  fin_cases b <;> simp [mul_ite]

theorem delta_one (z : Fin (q+1) → ℂ) :
    delta 1 z = MvPolynomial.eval z chargedVandermonde := by
  rw [chargedVandermonde_perm_expansion]
  simp only [delta, signC, smul_eq_mul, Pi.one_apply, one_pow, one_mul,
    map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X]

theorem component_J (T : Table (q+1) m) (β : Color (q+1)) :
    component (J q m T) β = chargedVandermonde * component T β := by
  apply sub_eq_zero.mp
  apply chargedMv_eval_zero
  intro z
  rw [map_sub, map_mul, eval_component, eval_component, expand_J, delta_one, sub_self]

theorem components_ext {T U : Table n m} (h : ∀ β, component T β = component U β) :
    T = U := by
  funext r
  rw [← chargedComponent_coeff T r, ← chargedComponent_coeff U r]
  exact congrArg _ (h _)

theorem J_injective (q m : ℕ) : Function.Injective (J q m) := by
  intro T U h
  letI : NoZeroDivisors (Poly (q+1)) := finiteMvPolynomial_noZeroDivisors ℂ (q+1)
  apply components_ext
  intro β
  apply mul_left_cancel₀ (chargedVandermonde_nonzero (q+1))
  rw [← component_J, ← component_J, h]

end
end FQHEResearch.StaticD02
