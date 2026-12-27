import FQHEResearch.ChargedB01PowerFluxProjection
import FQHEResearch.ChargedB02QPProductLiftCoeff

namespace FQHEResearch
open Polynomial Equiv Equiv.Perm
open scoped BigOperators

/-- Exact coefficients of the full actual differential tensor
projection, expanded only in allowed physical output flux indices. -/
theorem chargedPowerProjectOnList_delta_coeff {I : Type*} [Fintype I] {power q P D : ℕ}
    (A B C : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ) (l : List (Fin (q+1)))
    (hn : l.Nodup) (hall : ∀ i,i∈l) (hP : power*q≤P)
    (hrow : ∀ r k,k≤P→(chargedQPRowAction (A r) (B r) (C r) (X^k)).natDegree≤D)
    (j : Fin (q+1)→Fin (D+1)) :
    MvPolynomial.coeff (chargedExponentVector (fun i=>(j i).val))
      (chargedQPProjectOnList A B C T l
        ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^power))=
      ∑ r : Fin (q+1)→I,∑ π : chargedPowerCopies power (q+1),
      T r*chargedPowerCopySign π*
        ∏ i : Fin (q+1),
          (chargedQPRowAction (A (r i)) (B (r i)) (C (r i))
            (X^chargedPowerInputExponent π i)).coeff (j i).val := by
  classical
  unfold chargedQPProjectOnList
  rw [chargedVandermonde_power_expansion]
  simp only [chargedQPSecondRowsApply_sum,chargedQPSecondRowsApply_Cmul,Finset.mul_sum,
    MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro π hπ
  let p : Fin (q+1)→ℂ[X] := fun i=>X^chargedPowerInputExponent π i
  have hp : (∏ i : Fin (q+1),(MvPolynomial.X i : MvPolynomial (Fin (q+1)) ℂ)^chargedPowerInputExponent π i)=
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
  exact (chargedPowerInputExponent_bound π i).trans hP

/-- Physical basis amplitude tensor is linear in the true Slater
coefficient tensor and contracts every actual allowed output factor. -/
noncomputable def chargedPowerPhysicalTensorCoeff {I : Type*} [Fintype I] {power q D : ℕ}
    (T : (Fin (q+1)→I)→ℂ) (W : I→ℕ→Fin (D+1)→ℂ)
    (j : Fin (q+1)→Fin (D+1)) : ℂ :=
  ∑ r : Fin (q+1)→I,∑ π : chargedPowerCopies power (q+1),
    T r*chargedPowerCopySign π*
      ∏ i : Fin (q+1),W (r i) (chargedPowerInputExponent π i) (j i)

/-- Common product of nonzero normalization factors, independent
of row permutation, scales actual physical tensor coefficient
to the exact original differential projected coefficient. -/
theorem chargedPowerPhysicalTensorCoeff_scaled {I : Type*} [Fintype I] {power q P D : ℕ}
    (A B C : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ) (l : List (Fin (q+1)))
    (hn : l.Nodup) (hall : ∀ i,i∈l) (hP : power*q≤P)
    (hrow : ∀ r k,k≤P→(chargedQPRowAction (A r) (B r) (C r) (X^k)).natDegree≤D)
    (W : I→ℕ→Fin (D+1)→ℂ) (z : ℂ)
    (hW : ∀ r k j,k≤P→z*W r k j=
      (chargedQPRowAction (A r) (B r) (C r) (X^k)).coeff j.val)
    (j : Fin (q+1)→Fin (D+1)) :
    z^(q+1)*chargedPowerPhysicalTensorCoeff (power:=power) T W j=
      MvPolynomial.coeff (chargedExponentVector (fun i=>(j i).val))
        (chargedQPProjectOnList A B C T l
          ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^power)) := by
  classical
  rw [chargedPowerProjectOnList_delta_coeff A B C T l hn hall hP hrow]
  unfold chargedPowerPhysicalTensorCoeff
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro π hπ
  have hZ : z^(q+1)=∏ i : Fin (q+1),z := by simp
  rw [hZ]
  have he : (∏ i : Fin (q+1),z)*(T r*chargedPowerCopySign π*
        ∏ i : Fin (q+1),W (r i) (chargedPowerInputExponent π i) (j i))=
      T r*chargedPowerCopySign π*
        ∏ i : Fin (q+1),z*W (r i) (chargedPowerInputExponent π i) (j i) := by
    rw [Finset.prod_mul_distrib]
    ring
  rw [he]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  apply hW
  exact (chargedPowerInputExponent_bound π i).trans hP

end FQHEResearch
