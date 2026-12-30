import FQHEResearch.PairedH04Boundary
import FQHEResearch.JainOriginalSixConstraint
import FQHEResearch.JainVandermondeExpansion

open scoped BigOperators
namespace FQHEResearch.PairedH04
open MvPolynomial
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixCommonSums
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixNestedNativeRank
open FQHEResearch.JainSixLeadingProduct
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainSixNestedDelta
open FQHEResearch.JainSixSlice
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainActualResidualSupport
open FQHEResearch.JainActualQuotientExtrema
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainCalibrationSlices

variable {n : ℕ} (hn : 4 ≤ n)

theorem degree_seven (d : Exponent n) :
    orderedDegree 7 d = orderedDegree 6 d + d (seventh hn).val := by
  have h := orderedDegree_succ 6 (by omega) d
  simpa [particleAt,seventh,boundary] using h

theorem at_seventh (d : Fin 6 →₀ ℕ) (e : Block n false →₀ ℕ) :
    fullExp (by omega : 3 ≤ n) d e (seventh hn).val = e (seventh hn) := by
  exact DFunLike.congr_fun (outer_fullExp (by omega : 3 ≤ n) d e) (seventh hn)

theorem full_degree_seven (d : Fin 6 →₀ ℕ) (e : Block n false →₀ ℕ) :
    orderedDegree 7 (fullExp (by omega : 3 ≤ n) d e) = totalDegree6 d + e (seventh hn) := by
  rw [degree_seven hn, fullExp_six_degree, at_seventh]

open FQHEResearch.JainRowMonomialAction in
theorem vander_unit (n : ℕ) :
    coeff (exponentVector exponentLabel) (orderedVandermonde n) = 1 := by
  classical
  change coeff _ (JainVandermondeExpansion.orderedVanderR (R:=ℝ) n) = _
  rw [JainVandermondeExpansion.orderedVander_expansion, coeff_sum,
    Finset.sum_eq_single (1 : Equiv.Perm (Part n))]
  · rw [productTerm_monomial, coeff_monomial]
    simp [exponentVector]
  · intro σ _ hσ
    rw [productTerm_monomial, coeff_monomial]
    have he : exponentVector (fun i => exponentLabel (σ i)) ≠ exponentVector exponentLabel := by
      intro h
      apply hσ
      apply Equiv.ext
      intro i
      exact exponentLabel_injective n (DFunLike.congr_fun h i)
    simp [exponentVector] at he
    simp [exponentVector,he,Ne.symm he]
  · simp

include hn in
theorem vander_both :
    exactBound (orderedDegree 7) false 21
      (component (orderedDegree 6) 15 (orderedVandermonde n)) := by
  let d : Exponent n := exponentVector exponentLabel
  have h6 : orderedDegree 6 d = 15 := by
    rw [← full_splitExp (by omega : 3 ≤ n) d,fullExp_six_degree]
    unfold totalDegree6
    have he (i : Fin 6) : innerExp (by omega : 3 ≤ n) d i = i.val := insideFrame_label _ i
    simp_rw [he]
    decide
  have h7 : orderedDegree 7 d = 21 := by
    rw [degree_seven hn, h6]
    rfl
  refine ⟨?_,d,by rw [coeff_component, if_pos h6, vander_unit]; exact one_ne_zero,h7⟩
  have hv : exactBound (orderedDegree 7) false 21 (orderedVandermonde n) := by
    simpa [Finset.sum_range_succ] using orderedVander_odd_even_minimum n 1 7 (by omega)
  intro e he
  apply hv.1
  intro hz
  simp [coeff_component,hz] at he

end FQHEResearch.PairedH04
