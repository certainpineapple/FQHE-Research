import FQHEResearch.ChargedB02QPFluxDeltaProjection
import FQHEResearch.ChargedB02QPProductLiftCoeff

namespace FQHEResearch
open Polynomial Equiv Equiv.Perm
open scoped BigOperators

/-- Exact coefficients of the full actual differential tensor
projection, expanded only in allowed physical output flux indices. -/
theorem chargedQPProjectOnList_delta_coeff {I : Type*} [Fintype I] {q P D : ℕ}
    (A B C : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ) (l : List (Fin (q+1)))
    (hn : l.Nodup) (hall : ∀ i,i∈l) (hP : 2*q≤P)
    (hrow : ∀ r k,k≤P→(chargedQPRowAction (A r) (B r) (C r) (X^k)).natDegree≤D)
    (j : Fin (q+1)→Fin (D+1)) :
    MvPolynomial.coeff (chargedExponentVector (fun i=>(j i).val))
      (chargedQPProjectOnList A B C T l
        ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2))=
      ∑ r : Fin (q+1)→I,∑ π : Equiv.Perm (Fin (q+1)),∑ τ : Equiv.Perm (Fin (q+1)),
      T r*(((sign π : ℤ):ℂ)*((sign τ : ℤ):ℂ))*
        ∏ i : Fin (q+1),
          (chargedQPRowAction (A (r i)) (B (r i)) (C (r i))
            (X^chargedInputExponent π τ i)).coeff (j i).val := by
  classical
  unfold chargedQPProjectOnList
  rw [chargedVandermonde_sq_expansion]
  simp only [chargedQPSecondRowsApply_sum,chargedQPSecondRowsApply_Cmul,Finset.mul_sum,
    MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro π hπ
  apply Finset.sum_congr rfl
  intro τ hτ
  let p : Fin (q+1)→ℂ[X] := fun i=>X^chargedInputExponent π τ i
  have hp : (∏ i : Fin (q+1),(MvPolynomial.X i : MvPolynomial (Fin (q+1)) ℂ)^chargedInputExponent π τ i)=
      ∏ i : Fin (q+1),chargedLiftRow i (p i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [p,chargedLiftRow,Polynomial.eval₂_pow,Polynomial.eval₂_X]
  rw [hp,chargedQPSecondRowsApply_lifts A B C r l hn p]
  have hs : l.toFinset=Finset.univ := by ext i; simp [hall i]
  simp only [hs,Finset.mem_univ,if_true]
  rw [←mul_assoc,←map_mul,MvPolynomial.coeff_C_mul]
  rw [chargedQPProductLift_coeff]
  intro i
  apply hrow
  change (π i).val+(τ i).val≤P
  have hπ' := (π i).isLt
  have hτ' := (τ i).isLt
  omega

/-- Physical basis amplitude tensor is linear in the true Slater
coefficient tensor and contracts every actual allowed output factor. -/
noncomputable def chargedQPPhysicalTensorCoeff {I : Type*} [Fintype I] {q D : ℕ}
    (T : (Fin (q+1)→I)→ℂ) (W : I→ℕ→Fin (D+1)→ℂ)
    (j : Fin (q+1)→Fin (D+1)) : ℂ :=
  ∑ r : Fin (q+1)→I,∑ π : Equiv.Perm (Fin (q+1)),∑ τ : Equiv.Perm (Fin (q+1)),
    T r*(((sign π : ℤ):ℂ)*((sign τ : ℤ):ℂ))*
      ∏ i : Fin (q+1),W (r i) (chargedInputExponent π τ i) (j i)

/-- Common product of nonzero normalization factors, independent
of row permutation, scales actual physical tensor coefficient
to the exact original differential projected coefficient. -/
theorem chargedQPPhysicalTensorCoeff_scaled {I : Type*} [Fintype I] {q P D : ℕ}
    (A B C : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ) (l : List (Fin (q+1)))
    (hn : l.Nodup) (hall : ∀ i,i∈l) (hP : 2*q≤P)
    (hrow : ∀ r k,k≤P→(chargedQPRowAction (A r) (B r) (C r) (X^k)).natDegree≤D)
    (W : I→ℕ→Fin (D+1)→ℂ) (z : ℂ)
    (hW : ∀ r k j,k≤P→z*W r k j=
      (chargedQPRowAction (A r) (B r) (C r) (X^k)).coeff j.val)
    (j : Fin (q+1)→Fin (D+1)) :
    z^(q+1)*chargedQPPhysicalTensorCoeff T W j=
      MvPolynomial.coeff (chargedExponentVector (fun i=>(j i).val))
        (chargedQPProjectOnList A B C T l
          ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2)) := by
  classical
  rw [chargedQPProjectOnList_delta_coeff A B C T l hn hall hP hrow]
  unfold chargedQPPhysicalTensorCoeff
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro π hπ
  apply Finset.sum_congr rfl
  intro τ hτ
  have hZ : z^(q+1)=∏ i : Fin (q+1),z := by simp
  rw [hZ]
  have he : (∏ i : Fin (q+1),z)*(T r*(((sign π : ℤ):ℂ)*((sign τ : ℤ):ℂ))*
        ∏ i : Fin (q+1),W (r i) (chargedInputExponent π τ i) (j i))=
      T r*(((sign π : ℤ):ℂ)*((sign τ : ℤ):ℂ))*
        ∏ i : Fin (q+1),z*W (r i) (chargedInputExponent π τ i) (j i) := by
    rw [Finset.prod_mul_distrib]
    ring
  rw [he]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  apply hW
  change (π i).val+(τ i).val≤P
  have hp₀ := (π i).isLt
  have hp₁ := (τ i).isLt
  omega

end FQHEResearch
