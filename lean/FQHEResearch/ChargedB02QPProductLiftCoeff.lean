import FQHEResearch.ChargedB02QPFluxLiftDegree
import FQHEResearch.ChargedPhysicalLinearMap

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Coefficient of a product of actual one-coordinate affine
polynomials is exactly the product of the one-particle coefficients.
This is the tensor factorization used by the physical sphere
product-basis projection. -/
theorem chargedQPProductLift_coeff {q D : ℕ}
    (p : Fin (q+1)→ℂ[X]) (hp : ∀ i,(p i).natDegree≤D)
    (j : Fin (q+1)→Fin (D+1)) :
    MvPolynomial.coeff (chargedExponentVector (fun i=>(j i).val))
      (∏ i : Fin (q+1),chargedLiftRow i (p i))=
      ∏ i : Fin (q+1),(p i).coeff (j i).val := by
  classical
  have hl (i : Fin (q+1)) : chargedLiftRow i (p i)=
      ∑ k : Fin (D+1),MvPolynomial.C ((p i).coeff k.val)*(MvPolynomial.X i)^k.val := by
    conv_lhs => rw [←chargedCoefficientPolynomial_reconstruct (d:=D+1) (p i) (by have h:=hp i; omega)]
    simp only [chargedCoefficientPolynomial,chargedLiftRow,eval₂_finset_sum,eval₂_mul,
      eval₂_C,eval₂_pow,eval₂_X]
  simp_rw [hl,Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib,←map_prod,chargedExponentMonomial,MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hne
    have he : chargedExponentVector (fun i=>(k i).val)≠chargedExponentVector (fun i=>(j i).val) := by
      intro h
      apply hne
      have hh := Finsupp.equivFunOnFinite.symm.injective h
      funext i
      exact Fin.ext (congrFun hh i)
    simp [MvPolynomial.coeff_monomial,he,Ne.symm he]
  · simp

end FQHEResearch
