import FQHEResearch.JainResidualCoordinates
import FQHEResearch.JainPairHomogeneous
import FQHEResearch.JainVandermondeFactorization
import FQHEResearch.JainPrefixLeadingProduct

open scoped BigOperators
namespace FQHEResearch.JainResidualActualExtraction
open FQHEResearch.JainResidualCoordinates
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainMixedWeightModel
open FQHEResearch.JainMixedPairOffsets
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainVandermondeFactorization
open FQHEResearch.JainCrossVandermonde
open FQHEResearch.JainCrossLeading
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainPrefixLeadingProduct
open FQHEResearch.JainPairHomogeneous
open FQHEResearch.JainSaturatedDegree
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainProjectedCoefficient

noncomputable def residualLeading (k : ℕ) (Q : Poly (k+2)) : Poly (k+2) :=
  leadingPrefix (fun j => rootAdjusted 1 j.val) Q

/-- Actual leading extraction commutes with multiplication by
the physical Δ^{p−1}; cross part contributes exactly a monomial,
within-pair part remains actual pair product, quotient is
simultaneous prefix-leading. -/
theorem remultiplied_leading_polynomial (k p : ℕ) (Q : Poly (k+2))
    (hQ : minimumPrefix (fun j => rootAdjusted 1 j.val) Q) :
    leadingPrefix
      (fun j => latePrefixTotal (k+2) (p-1) j.val+(p-1)*j.val+rootAdjusted 1 j.val)
      ((orderedVandermonde (k+2))^(p-1)*Q)=
      MvPolynomial.monomial (crossExponent (fun _ : CrossCopy (k+2) (p-1) => false)) 1*
        (wordPairProduct (fun _ : Fin (k+2) => p-1)*residualLeading k Q) := by
  let C : Fin (k+3) → ℕ := fun j => latePrefixTotal (k+2) (p-1) j.val
  let D : Fin (k+3) → ℕ := fun j => (p-1)*j.val
  let B : Fin (k+3) → ℕ := fun j => rootAdjusted 1 j.val
  let X := crossVandermonde (k+2) (p-1)
  let Y := wordPairProduct (fun _ : Fin (k+2) => p-1)
  have hX : minimumPrefix C X := crossVandermonde_minPrefix (k+2) (p-1)
  have hYh : homogeneousPrefix D Y := wordPairProduct_homogeneous (k+2) (p-1)
  have hY := homogeneous_minimum D Y hYh
  have hYQ : minimumPrefix (fun j=>D j+B j) (Y*Q) := minimumPrefix_mul D B Y Q hY hQ
  rw [orderedVandermonde_power_factor,mul_assoc]
  have he : (fun j : Fin (k+3) => C j+D j+B j)=(fun j => C j+(D j+B j)) := by
    funext j
    omega
  change leadingPrefix (fun j => C j+D j+B j) (X*(Y*Q))=_
  rw [he,leadingPrefix_mul C (fun j=>D j+B j) X (Y*Q) hX hYQ,
    leadingPrefix_mul D B Y Q hY hQ,
    homogeneous_leading_eq D Y hYh]
  unfold C X
  rw [crossVandermonde_leading]
  rfl

/-- ACTUAL literal base coefficient identification, for any p:
physical projected quotient remultiplied by Δ^{p−1} has exactly
the actual mixed coefficient of the residual leading polynomial,
at the actual requested electronic exponent. This is the missing
hbase bridge in transported_target_rows, modulo proven lower
bounds/divisibility of the actual quotient. -/
theorem actual_remultiplied_coefficient (k p : ℕ) (hp : 0<p)
    (Q : Poly (k+2)) (hQ : minimumPrefix (fun j => rootAdjusted 1 j.val) Q)
    (s : Fin (k+2) → Bool) (hs : validWord (active k) s) :
    MvPolynomial.coeff (exponentVector (requestedExponent p (physicalWord s)))
      ((orderedVandermonde (k+2))^(p-1)*Q)=
        mixedCoeff (residualLeading k Q) (baseA k) (baseB k) (fun _=>p-1) s := by
  let d := exponentVector (requestedExponent p (physicalWord s))
  let E : Fin (k+3) → ℕ := fun j =>
    latePrefixTotal (k+2) (p-1) j.val+(p-1)*j.val+rootAdjusted 1 j.val
  have hdeg : atMinimum E d := by
    intro j
    unfold d E
    rw [requested_residual_shift k p hp s hs,prefixDegree_add,crossLate_degree,
      residual_word_prefix k p j.val (Nat.le_of_lt_succ j.isLt) s]
    omega
  have h := congrArg (MvPolynomial.coeff d) (remultiplied_leading_polynomial k p Q hQ)
  change MvPolynomial.coeff d (leadingPrefix E ((orderedVandermonde (k+2))^(p-1)*Q))=_ at h
  rw [coeff_leadingPrefix,if_pos hdeg] at h
  change MvPolynomial.coeff d ((orderedVandermonde (k+2))^(p-1)*Q)=_
  rw [h]
  unfold d mixedCoeff
  rw [requested_residual_shift k p hp s hs,MvPolynomial.coeff_monomial_mul]
  simp

/-- The transported-target theorem's exact native base hypothesis
is now derived from the physical quotient factorization and
its actual lower bound, not supplied as coefficient equality. -/
theorem residual_native_base (k q : ℕ) (hq : 0<q) (Q : Poly (k+2))
    (hQ : minimumPrefix (fun j => rootAdjusted 1 j.val) Q)
    (hdiv : shiftedProjectedPolynomial (k+2) q (FQHEResearch.JainElectronicGlobalChain.physicalM (k+2) q)=
       (orderedVandermonde (k+2))^(q-1)*Q)
    (s : Fin (k+2) → Bool) (hs : validWord (active k) s) :
    mixedCoeff (residualLeading k Q) (baseA k) (baseB k) (fun _=>q-1) s=
      MvPolynomial.coeff (exponentVector (requestedExponent q (physicalWord s)))
        (shiftedProjectedPolynomial (k+2) q (FQHEResearch.JainElectronicGlobalChain.physicalM (k+2) q)) := by
  rw [hdiv,actual_remultiplied_coefficient k q hq Q hQ s hs]

end FQHEResearch.JainResidualActualExtraction
