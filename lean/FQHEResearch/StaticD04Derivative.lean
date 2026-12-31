import FQHEResearch.StaticD04Fischer
import FQHEResearch.StaticD03NoKernel
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Single guiding center creation and annihilation. -/

namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped ComplexConjugate InnerProductSpace
noncomputable section

variable {s d : ℕ} {x : P s}

theorem mass_step (m : Index s) (i : Fin s) :
    mass (m + Finsupp.single i 1) = mass m * (m i + 1:ℝ) := by
  unfold mass
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => (Nat.factorial (m j) : ℝ)) (Finset.mem_univ i)]
  have he (j) (hj : j ∈ Finset.univ.erase i) :
      (Nat.factorial ((m + Finsupp.single i 1 : Index s) j) : ℝ) = Nat.factorial (m j) := by
    simp [(Finset.mem_erase.mp hj).1, Ne.symm (Finset.mem_erase.mp hj).1]
  rw [Finset.prod_congr rfl he]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  ring

theorem derivative_coeff (m : Index s) (i : Fin s) (x : P s) :
    coeff m (pderiv i x) = coeff (m + Finsupp.single i 1) x * (m i + 1:ℂ) := by
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, coeff_add, coeff_add, hx, hy, add_mul]
  | monomial n a =>
    rw [pderiv_monomial,coeff_monomial,coeff_monomial]
    by_cases h : n = m + Finsupp.single i 1
    · subst n
      simp
    rw [if_neg h,zero_mul]
    split_ifs with he
    · by_cases hn : n i = 0
      · simp [hn]
      exact (h (by rw [← he,Finsupp.sub_add_single_one_cancel hn])).elim
    · rfl

theorem inner_monomial (m : Index s) (a : ℂ) (y : P s) :
    ⟪monomial m a,y⟫_ℂ = (mass m:ℂ) * conj a * coeff m y := by
  rw [inner_eq,pairing_on support_monomial_subset,Finset.sum_singleton,coeff_monomial,if_pos rfl]

theorem inner_X (i : Fin s) (x y : P s) :
    ⟪X i * x,y⟫_ℂ = ⟪x,pderiv i y⟫_ℂ := by
  induction x using MvPolynomial.induction_on' with
  | add x z hx hz => rw [mul_add, inner_add_left, inner_add_left, hx, hz]
  | monomial m a =>
    rw [mul_comm, X, monomial_mul, inner_monomial, inner_monomial,
      derivative_coeff, mass_step]
    push_cast
    ring

theorem derivative_grade (hx : x.IsHomogeneous d) (i : Fin s) :
    (pderiv i x).IsHomogeneous (d-1) := by
  intro m hm
  rw [derivative_coeff] at hm
  have he := hx (left_ne_zero_of_mul hm)
  simp only [map_add, Finsupp.weight_single, Pi.one_apply, one_smul] at he
  omega

end
end FQHEResearch.StaticD04
