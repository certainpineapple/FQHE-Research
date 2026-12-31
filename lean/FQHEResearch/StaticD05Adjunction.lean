import FQHEResearch.StaticD05Scalar

/-! Gaussian integration by parts for all polynomial inputs. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

def fact (a : Power) : ℂ := ∏ i, ((a i).factorial : ℂ)

theorem fact_inc (a : Power) (i : Fin 4) :
    fact (Finsupp.single i 1 + a) = (1 + (a i : ℂ)) * fact a := by
  unfold fact
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => ((a k).factorial : ℂ)) (Finset.mem_univ i)]
  rw [Finsupp.add_apply,Finsupp.single_eq_same,add_comm 1 (a i),Nat.factorial_succ]
  push_cast
  rw [add_comm (a i : ℂ),mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro k hk
  rw [Pi.add_apply,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hk).1.symm,zero_add]

theorem mono_gaussian_deriv (a b : Power) (c d : ℂ) (i : Fin 4) :
    scalar (X i * monomial a c) (monomial b d) =
      scalar (monomial a c) (pderiv i (monomial b d)) := by
  rw [X,monomial_mul,one_mul,pderiv_monomial,monomial_scalar,monomial_scalar]
  by_cases h : Finsupp.single i 1 + a = b
  · subst b
    rw [if_pos rfl,add_tsub_cancel_left,if_pos rfl,Finsupp.add_apply,
      Finsupp.single_eq_same,← fact,← fact,fact_inc]
    push_cast; ring
  rw [if_neg h]
  by_cases hz : b i = 0
  · simp [hz]
  have hle : Finsupp.single i 1 ≤ b := by
    intro k
    by_cases hk : k = i
    · subst k
      rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne (Ne.symm hk)]; exact Nat.zero_le _
  have hn : a ≠ b - Finsupp.single i 1 := fun he => h (by rw [he,add_tsub_cancel_of_le hle])
  rw [if_neg hn,mul_zero,mul_zero]

theorem gaussian_deriv (i : Fin 4) (f g : P 4) :
    scalar (X i * f) g = scalar f (pderiv i g) := by
  induction f using MvPolynomial.induction_on' with
  | add _ _ h k => rw [mul_add,scalar_add_left,scalar_add_left,h,k]
  | monomial a c =>
    induction g using MvPolynomial.induction_on' with
    | add _ _ h k => rw [map_add,scalar_add_right,scalar_add_right,h,k]
    | monomial b d => exact mono_gaussian_deriv a b c d i

theorem scalar_sum {I : Type*} (s : Finset I) (f : I → P 4) (g : P 4) :
    scalar (∑ i ∈ s, f i) g = ∑ i ∈ s, scalar (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scalar,kernel]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,scalar_add_left,ih]

end
end FQHEResearch.StaticD05.Four
