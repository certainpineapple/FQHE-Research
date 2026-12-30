import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Product of one-variable linear functionals on a labelled polynomial. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

abbrev Many (n : ℕ) (R : Type*) [CommRing R] := MvPolynomial (Fin n) R
abbrev Test (R : Type*) [CommRing R] := Polynomial R →ₗ[R] R

def testWeight (S : Fin n → Test R) (d : Fin n →₀ ℕ) : R :=
  ∏ i, S i (Polynomial.X ^ d i)

def moment (S : Fin n → Test R) : Many n R →ₗ[R] R :=
  Finsupp.lsum R (fun d => LinearMap.mulRight R (testWeight S d))

theorem moment_mono (S : Fin n → Test R) (d : Fin n →₀ ℕ) (c : R) :
    moment S (monomial d c) = c * ∏ i, S i (Polynomial.X ^ d i) :=
  Finsupp.lsum_single R (fun d => LinearMap.mulRight R (testWeight S d)) d c

theorem moment_C (S : Fin n → Test R) (c : R) (p : Many n R) :
    moment S (C c * p) = c * moment S p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem moment_X (S : Fin n → Test R) (d : Fin n → ℕ) :
    moment S (∏ i, X i ^ d i) = ∏ i, S i (Polynomial.X ^ d i) := by
  let e := Finsupp.equivFunOnFinite.symm d
  have he : (∏ i, X i ^ d i : Many n R) = monomial e 1 := by
    rw [← prod_X_pow_eq_monomial]
    symm
    change (∏ i ∈ e.support, X i ^ e i) = ∏ i, X i ^ e i
    exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      rw [show e i = 0 by simpa using hi, pow_zero]
  rw [he, moment_mono, one_mul]
  rfl

def atVar (i : Fin n) : Polynomial R →ₐ[R] Many n R := Polynomial.aeval (X i)

theorem moment_product (S : Fin n → Test R) (p : Fin n → Polynomial R) :
    moment S (∏ i, atVar i (p i)) = ∏ i, S i (p i) := by
  let t (i : Fin n) := Finset.range ((p i).natDegree+1)
  have he (i : Fin n) :
      p i = ∑ j ∈ t i, (p i).coeff j • (Polynomial.X : Polynomial R)^j := by
    simp only [t, Polynomial.smul_eq_C_mul]
    exact (p i).as_sum_range_C_mul_X_pow
  have hl (i) : atVar i (p i) = ∑ j ∈ t i, C ((p i).coeff j) * (X i : Many n R)^j := by
    conv_lhs => rw [he i]
    simp only [map_sum, map_smul, map_pow, atVar, Polynomial.aeval_X, smul_eq_C_mul]
  have hr (i) : S i (p i) = ∑ j ∈ t i, (p i).coeff j * S i (Polynomial.X^j) := by
    conv_lhs => rw [he i]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [hl, hr]
  rw [Finset.prod_univ_sum, Finset.prod_univ_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.prod_mul_distrib, ← map_prod, moment_C, moment_X, Finset.prod_mul_distrib]

end FQHEResearch.LaughlinE03