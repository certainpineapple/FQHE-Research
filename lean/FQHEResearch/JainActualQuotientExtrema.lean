import FQHEResearch.JainActualVandermondeDivisibility
import FQHEResearch.JainActualProjectedExtrema
import FQHEResearch.JainElectronicNativeNormalization
import FQHEResearch.JainResidualCoordinates

open scoped BigOperators
namespace FQHEResearch.JainActualQuotientExtrema
open FQHEResearch.JainActualVandermondeDivisibility
open FQHEResearch.JainActualProjectedExtrema
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainParticleMaxGrade
open FQHEResearch.JainActualSubsetDegree
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainResidualCoordinates
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainElectronicNativeNormalization
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainSaturatedDegree

/-- Native root coefficient actual nonzero, hence the actual full
shifted polynomial and its ordinary quotient are not zero. -/
theorem native_polynomial_ne_zero (k q : ℕ) (hq : 0<q) :
    shiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)≠0 := by
  intro hz
  let r : Fin (k+3) → Bool := physicalWord (fun _ : Fin (k+3) => false)
  have hL : r 0=true := by simp [r,physicalWord,active]
  have hR : r (Fin.last (k+2))=true := by simp [r,physicalWord,active]
  have hI : internalWord r=fun _=>false := by
    funext i
    have hi := i.isLt
    have ha : active (k+1) (Fin.castSucc i.succ)=true := by
      simp [active]
    simp [internalWord,r,physicalWord,ha]
  have he := actual_root_native k q hq r hL hR hI
  rw [hz,MvPolynomial.coeff_zero] at he
  have hc := native_common_ne (k+1) q hq
  have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  have hX : parameter (q : ℝ)≠0 := by unfold parameter; positivity
  exact (mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hqR)) (pow_ne_zero _ hX)) he.symm

/-- Exact cancellation of native q versus q−1 divisor minimum:
the ordinary residual shifted lower bound is exactly the q=1
graded degree for ALL ordered prefixes, odd and even. -/
theorem actual_residual_ordered_min (n q : ℕ) (hq : 0<q)
    (Q : Poly n) (hQ : Q≠0)
    (hdiv : shiftedProjectedPolynomial n q (physicalM n q)=
      (orderedVandermonde n)^(q-1)*Q)
    (j : ℕ) (hj : j≤2*n) :
    degreeBound (orderedDegree j) false (subsetMinimum 1 j) Q := by
  have hprod := actual_ordered_minimum n q (physicalM n q) j hj
  rw [hdiv, mul_comm ((orderedVandermonde n)^(q-1)) Q] at hprod
  have hd := orderedVander_odd_even_minimum n (q-1) j hj
  have h := quotient_gradeBound (orderedDegree j) (orderedDegree_add j) false
    (subsetMinimum q j) ((q-1)*(∑ i∈Finset.range j,i))
    Q ((orderedVandermonde n)^(q-1)) hQ hprod hd
  have he : subsetMinimum q j-(q-1)*(∑ i∈Finset.range j,i)=subsetMinimum 1 j := by
    unfold subsetMinimum
    have hq1 : q=q-1+1 := by omega
    have hh : q*(∑ i∈Finset.range j,i)=
        (q-1)*(∑ i∈Finset.range j,i)+(∑ i∈Finset.range j,i) := by
      calc
        _ = (q-1+1)*(∑ i∈Finset.range j,i) := by rw [← hq1]
        _ = _ := by ring
    rw [hh,one_mul]
    omega
  rwa [he] at h

/-- Exact actual residual coordinate maximum, not an assumed
sphere degree cap: subtract actual attained Δ maximum from
actual shifted projected maximum to get 3n−2. -/
theorem actual_residual_coordinate_max (n q : ℕ) (hn : 0<n) (hq : 0<q)
    (Q : Poly n) (hQ : Q≠0)
    (hdiv : shiftedProjectedPolynomial n q (physicalM n q)=
      (orderedVandermonde n)^(q-1)*Q) (c : Fin n × Bool) :
    degreeBound (coordinateDegree c) true (3*n-2) Q := by
  have hp := actual_coordinate_max n q hn c
  rw [hdiv, mul_comm ((orderedVandermonde n)^(q-1)) Q] at hp
  have hd := orderedVander_coordinate_max n (q-1) c
  have h := quotient_gradeBound (coordinateDegree c) (coordinateDegree_add c) true
    (q*(2*n-1)+n-1) ((q-1)*(2*n-1)) Q ((orderedVandermonde n)^(q-1)) hQ hp hd
  have he : q*(2*n-1)+n-1-(q-1)*(2*n-1)=3*n-2 := by
    have hq1 : q=q-1+1 := by omega
    have hh : q*(2*n-1)=(q-1)*(2*n-1)+(2*n-1) := by
      calc
        _ = (q-1+1)*(2*n-1) := by rw [← hq1]
        _ = _ := by ring
    rw [hh]
    omega
  rwa [he] at h

/-- Even pair prefix grade and ordered particle prefix grade agree
exactly at 2j, by actual ordered label 2i+b. -/
theorem orderedDegree_even {n : ℕ} (j : ℕ) (d : Exponent n) :
    orderedDegree (2*j) d=prefixDegree j d := by
  unfold orderedDegree prefixDegree
  apply Finset.sum_congr rfl
  intro c _
  rcases c with ⟨i,b⟩
  have he : exponentLabel (i,b)<2*j ↔ i.val<j := by
    cases b
    · change 2*i.val+0<2*j ↔ _; omega
    · change 2*i.val+1<2*j ↔ _; omega
  simp [he]

theorem actual_residual_even_min (n q : ℕ) (hq : 0<q)
    (Q : Poly n) (hQ : Q≠0)
    (hdiv : shiftedProjectedPolynomial n q (physicalM n q)=
      (orderedVandermonde n)^(q-1)*Q) :
    minimumPrefix (fun j => rootAdjusted 1 j.val) Q := by
  intro d hd j
  have hj : 2*j.val≤2*n := by have h:=j.isLt; omega
  have h := actual_residual_ordered_min n q hq Q hQ hdiv (2*j.val) hj d hd
  change subsetMinimum 1 (2*j.val)≤orderedDegree (2*j.val) d at h
  rw [orderedDegree_even] at h
  change rootAdjusted 1 j.val ≤ prefixDegree j.val d
  rw [rootAdjusted_minimum 1 j.val (by omega)]
  exact h

end FQHEResearch.JainActualQuotientExtrema
