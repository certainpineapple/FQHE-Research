import FQHEResearch.StaticD05Fock
import FQHEResearch.StaticD06Frame

/-! Multiplication and differentiation are adjoints for the planar
Fischer product. The unscaled tensor uses ordered particle words. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05.Four MvPolynomial
open scoped InnerProductSpace
noncomputable section

def pairing (d : ℕ) (f g : P 4) : ℂ := ⟪tensor d f,tensor d g⟫_ℂ / d.factorial

theorem deriv_commute (i j : Fin 4) (g : P 4) :
    pderiv i (pderiv j g) = pderiv j (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ ih ih' => simp only [map_add,ih,ih']
  | mul_X g k ih =>
    have hz (a b : Fin 4) : pderiv a (pderiv b (X k : P 4)) = 0 := by
      by_cases h : k = b
      · simp [h]
      rw [pderiv_X_of_ne h,map_zero]
    simp only [pderiv_mul,map_add,hz,ih]
    ring

theorem inner_X (d : ℕ) (i : Fin 4) (f g : P 4) :
    ⟪tensor (d+1) (X i * f),tensor (d+1) g⟫_ℂ =
      (d+1:ℂ) * ⟪tensor d f,tensor d (pderiv i g)⟫_ℂ := by
  have h (n : ℕ) (f g : P 4) :
      ⟪tensor (n+1) (X i * f),tensor (n+1) g⟫_ℂ =
        ⟪tensor n f,tensor n (pderiv i g)⟫_ℂ +
        ∑ j, ⟪tensor n (X i * pderiv j f),tensor n (pderiv j g)⟫_ℂ := by
    rw [inner_step]
    have he (j : Fin 4) : pderiv j (X i * f) = (if j = i then f else 0) + X i * pderiv j f := by
      by_cases hij : j = i
      · simp [hij,pderiv_mul,add_comm]
      · simp [pderiv_mul,pderiv_X_of_ne (Ne.symm hij),hij]
    simp only [he,map_add,inner_add_left,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
    · intro j _ hj
      rw [if_neg hj,map_zero,inner_zero_left]
    · simp
  induction d generalizing f g with
  | zero =>
    have hz (a : P 4) : tensor 0 (X i * a) = 0 := by
      ext w
      change constantCoeff (X i * a) = (0:ℂ)
      rw [map_mul,constantCoeff_X,zero_mul]
    rw [h]
    simp only [hz,inner_zero_left,Finset.sum_const_zero,add_zero,Nat.cast_zero,zero_add,one_mul]
  | succ n ih =>
    rw [h]
    simp_rw [ih]
    simp_rw [show ∀ j, pderiv i (pderiv j g) = pderiv j (pderiv i g) from fun j => deriv_commute i j g]
    rw [← Finset.mul_sum, ← inner_step]
    push_cast
    ring

theorem pairing_X (d : ℕ) (i : Fin 4) (f g : P 4) :
    pairing (d+1) (X i * f) g = pairing d f (pderiv i g) := by
  rw [pairing,pairing,inner_X,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_div_mul_left _ _ (by exact_mod_cast Nat.succ_ne_zero d)

theorem pairing_swap (d : ℕ) (f g : P 4) : star (pairing d f g) = pairing d g f := by
  simp [pairing,mul_comm]

theorem pairing_mul (d : ℕ) (z : ℂ) (f g : P 4) :
    pairing d f (C z * g) = z * pairing d f g := by
  rw [← smul_eq_C_mul,pairing,pairing,map_smul,inner_smul_right,mul_div_assoc]

end
end FQHEResearch.StaticD06
