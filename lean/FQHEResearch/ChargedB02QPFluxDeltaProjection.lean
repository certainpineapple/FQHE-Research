import FQHEResearch.ChargedB02QPFluxProductAction
import FQHEResearch.ChargedVandermondeExpansion

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedQPSecondRowsApply_delta_flux {I : Type*} {q P D : ℕ}
    (A B C : I→ℂ[X]) (r : Fin (q+1)→I) (l : List (Fin (q+1)))
    (hn : l.Nodup) (hall : ∀ i,i∈l) (hP : 2*q≤P)
    (hrow : ∀ r k,k≤P→(chargedQPRowAction (A r) (B r) (C r) (X^k)).natDegree≤D) :
    chargedQPSecondRowsApply A B C r l
      ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2)∈JainA02FluxBasis.FluxSpace q D := by
  classical
  let S := JainA02FluxBasis.FluxSpace q D
  rw [chargedVandermonde_sq_expansion]
  simp only [chargedQPSecondRowsApply_sum,chargedQPSecondRowsApply_Cmul]
  apply S.sum_mem
  intro π hπ
  apply S.sum_mem
  intro τ hτ
  change (algebraMap ℂ (MvPolynomial (Fin (q+1)) ℂ)) _*chargedQPSecondRowsApply A B C r l
    (∏ i : Fin (q+1),(MvPolynomial.X i : MvPolynomial (Fin (q+1)) ℂ)^chargedInputExponent π τ i)∈S
  rw [←Algebra.smul_def]
  apply S.smul_mem
  let p : Fin (q+1)→ℂ[X] := fun i=>X^chargedInputExponent π τ i
  have hp : (∏ i : Fin (q+1),(MvPolynomial.X i : MvPolynomial (Fin (q+1)) ℂ)^chargedInputExponent π τ i)=
      ∏ i : Fin (q+1),chargedLiftRow i (p i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [p,chargedLiftRow,Polynomial.eval₂_pow,Polynomial.eval₂_X]
  rw [hp,chargedQPSecondRowsApply_lifts A B C r l hn p]
  have hs : l.toFinset=Finset.univ := by ext i; simp [hall i]
  simp only [hs,Finset.mem_univ,if_true]
  apply chargedQP_product_lift_flux
  intro i
  apply hrow
  change (π i).val+(τ i).val≤P
  have hπ' := (π i).isLt
  have hτ' := (τ i).isLt
  omega

theorem chargedQPProjectOnList_delta_flux {I : Type*} [Fintype I] {q P D : ℕ}
    (A B C : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ) (l : List (Fin (q+1)))
    (hn : l.Nodup) (hall : ∀ i,i∈l) (hP : 2*q≤P)
    (hrow : ∀ r k,k≤P→(chargedQPRowAction (A r) (B r) (C r) (X^k)).natDegree≤D) :
    chargedQPProjectOnList A B C T l
      ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2)∈JainA02FluxBasis.FluxSpace q D := by
  classical
  let S := JainA02FluxBasis.FluxSpace q D
  unfold chargedQPProjectOnList
  apply S.sum_mem
  intro r hr
  change (algebraMap ℂ (MvPolynomial (Fin (q+1)) ℂ)) (T r)*chargedQPSecondRowsApply A B C r l
    ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2)∈S
  rw [←Algebra.smul_def]
  apply S.smul_mem
  exact chargedQPSecondRowsApply_delta_flux A B C r l hn hall hP hrow

end FQHEResearch
