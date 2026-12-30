import FQHEResearch.PairedH04Native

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



open FQHEResearch.JainCommonDirectionDivisibility
open FQHEResearch.JainLocalRankTransfer
open FQHEResearch.JainActualLocalFunctional (LocalPoly)

theorem leading_target {n : ℕ} (hn : 4 ≤ n) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (Q : Poly n) (hne : Q ≠ 0)
    (hQ : shiftedProjectedPolynomial n q (physicalM n q) = (orderedVandermonde n)^(q-1)*Q) :
    leading hn p ((orderedVandermonde n)^(p-1)*Q) =
      C ((outerPart hn 6 (externalLeading n))^(p-1)) *
        (MvPolynomial.map C (delta6^(p-1)) * leading hn 1 Q) := by
  let D := component (orderedDegree 6) 15 (orderedVandermonde n)
  let R := component (orderedDegree 6) 24 Q
  have hv := vander_both hn
  have hr : degreeBound (orderedDegree 7) false 33 R := by
    have h := actual_residual_ordered_min n q hq Q hne hQ 7 (by omega)
    have h' : degreeBound (orderedDegree 7) false 33 Q := by
      simpa [JainActualSubsetDegree.subsetMinimum,Finset.sum_range_succ,
        JainRowSaturation.shiftedRow] using h
    intro d hd
    apply h'
    intro hz
    simp [R,coeff_component,hz] at hd
  unfold leading
  rw [six_target_component_quotient n p q (by omega) hp hq Q hne hQ,
    show 21*p+12 = (p-1)*21+33 by omega,
    component_mul_min _ (orderedDegree_add 7) _ _ (D^(p-1)) R
      (exactBound_pow_grade _ (orderedDegree_add 7) (by simp [orderedDegree])
        false 21 (p-1) D hv).1 hr,
    component_pow_min _ (orderedDegree_add 7) (by simp [orderedDegree]) 21 (p-1) D hv,
    map_mul,map_pow,(delta_part hn).2,mul_pow,map_pow,map_pow]
  rw [mul_assoc]

/-- One common six-variable direction at the minimal seventh power.
Exact division by the internal and external factors allows p < q. -/
theorem seven_rank (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ∃ U : LocalPoly, ∀ (n : ℕ) (hn : 4 ≤ n) (Q : Poly n),
      Q ≠ 0 →
      unshiftedProjectedPolynomial n q (physicalM n q) = (orderedVandermonde n)^(q-1)*Q →
      ∀ e : Block n false →₀ ℕ, e (seventh hn) = 6*p+3 →
        ∃ a : ℝ, ordinarySlice (by omega : 3 ≤ n) p e ((orderedVandermonde n)^(p-1)*Q) =
          a • U := by
  obtain ⟨U,V,hU,hV⟩ := common_directions_divisible q hq
  let W := V - C (6*(q:ℝ))*U
  have hw : nativeDirection q = delta6^(q-1)*W := by
    unfold W nativeDirection
    rw [hU,hV]
    ring
  refine ⟨delta6^(p-1)*W,?_⟩
  intro n hn Q hne hQ e he
  letI : NoZeroDivisors (ExtPoly n) := extPoly_noZeroDivisors n
  letI : IsDomain (ExtPoly n) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  have hd := shifted_quotient n q Q hQ
  have hz := actual_shifted_Q_ne Q hne
  obtain ⟨A,hA⟩ := native_rank hn q hq (physicalM n q)
  rw [hd,leading_target hn q q hq hq _ hz hd] at hA
  obtain ⟨B,E,hB⟩ := arbitrary_inner_remultiply (C : ℝ →+* ExtPoly n)
    (C_injective _ _) _ A 0 (pow_ne_zero (q-1) (delta_part hn).1)
    _ (delta6^(p-1)) _ _ _ W (pow_ne_zero _ delta6_ne) hw hw
    (leading hn 1 (particleMonomial n*Q)) (by rw [map_zero,zero_mul,add_zero,hA])
  let F := (outerPart hn 6 (externalLeading n))^(p-1)
  refine ⟨coeff e (F*(B+E)),?_⟩
  rw [← leading_slice hn _ _ e he, show particleMonomial n*((orderedVandermonde n)^(p-1)*Q) =
    (orderedVandermonde n)^(p-1)*(particleMonomial n*Q) by ring,
    leading_target hn p q hp hq _ hz hd,hB,← add_mul,← map_add,← mul_assoc,← map_mul,
    slice_direction]

end FQHEResearch.PairedH04
