import FQHEResearch.ChargedDeltaFactor
import FQHEResearch.ChargedProjectedTensor
import Mathlib.LinearAlgebra.Vandermonde

namespace FQHEResearch
open Matrix Equiv Equiv.Perm
open scoped BigOperators

theorem chargedVandermonde_eq_det (q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin q) ℂ) =
      (Matrix.vandermonde (fun i : Fin q=> (MvPolynomial.X i : MvPolynomial (Fin q) ℂ))).det := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin q) ℂ) :=
    finiteMvPolynomial_noZeroDivisors ℂ q
  rw [Matrix.det_vandermonde]
  simp only [chargedVandermonde,chargedDifference,Finset.prod_filter,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i hi
  have he : (Finset.univ : Finset (Fin q)).filter (fun j=>i<j)=Finset.Ioi i := by
    ext j
    simp
  rw [←he,Finset.prod_filter]

theorem chargedVandermonde_perm_expansion (q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin q) ℂ) =
      ∑ π : Equiv.Perm (Fin q), (MvPolynomial.C ((sign π : ℤ):ℂ)*
        ∏ i : Fin q, (MvPolynomial.X i : MvPolynomial (Fin q) ℂ)^(π i).val) := by
  classical
  rw [chargedVandermonde_eq_det]
  rw [←Matrix.det_transpose,Matrix.det_apply]
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply,Units.smul_def,zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro π hπ
  rw [map_intCast]

theorem chargedVandermonde_sq_expansion (q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin q) ℂ)^2 =
      ∑ π : Equiv.Perm (Fin q), ∑ τ : Equiv.Perm (Fin q),
        (MvPolynomial.C (((sign π : ℤ):ℂ)*((sign τ : ℤ):ℂ))*
          ∏ i : Fin q, (MvPolynomial.X i : MvPolynomial (Fin q) ℂ)^chargedInputExponent π τ i) := by
  classical
  rw [chargedVandermonde_perm_expansion,pow_two,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π hπ
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [map_mul]
  have he : (∏ i : Fin q,(MvPolynomial.X i : MvPolynomial (Fin q) ℂ)^chargedInputExponent π τ i) =
      (∏ i : Fin q,(MvPolynomial.X i : MvPolynomial (Fin q) ℂ)^(π i).val) *
      (∏ i : Fin q,(MvPolynomial.X i : MvPolynomial (Fin q) ℂ)^(τ i).val) := by
    simp only [chargedInputExponent,pow_add,Finset.prod_mul_distrib]
  rw [he]
  ring

end FQHEResearch
