import FQHEResearch.PairedH04Degree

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

/-- Simultaneous minimum in the first six and the first seven
electronic labels. Every label includes the auxiliary shift by one. -/
noncomputable def leading (p : ℕ) (P : Poly n) : Nested n :=
  splitPoly (by omega : 3 ≤ n) (component (orderedDegree 7) (21*p+12)
    (component (orderedDegree 6) (15*p+9) P))

noncomputable def outerPart (k : ℕ) (A : ExtPoly n) : ExtPoly n :=
  ∑ e ∈ A.support, if e (seventh hn) = k then monomial e (coeff e A) else 0

theorem outerPart_coeff (k : ℕ) (A : ExtPoly n) (e : Block n false →₀ ℕ) :
    coeff e (outerPart hn k A) = if e (seventh hn) = k then coeff e A else 0 := by
  classical
  unfold outerPart
  rw [coeff_sum, Finset.sum_eq_single e]
  · split <;> simp_all
  · intro b _ hb
    split <;> simp [coeff_monomial,hb,hb.symm]
  · intro he
    have hz := not_ne_iff.mp (fun h => he (mem_support_iff.mpr h))
    simp [hz]

theorem leading_coeff (p : ℕ) (P : Poly n) (d : Fin 6 →₀ ℕ) (e : Block n false →₀ ℕ) :
    coeff e (coeff d (leading hn p P)) =
      if e (seventh hn) = 6*p+3 ∧ totalDegree6 d = sixDegree p then
        coeff (fullExp (by omega) d e) P else 0 := by
  rw [leading,splitPoly_coeff,coeff_component,coeff_component,full_degree_seven hn,
    fullExp_six_degree]
  unfold sixDegree
  split_ifs <;> first | rfl | omega

theorem leading_slice (p : ℕ) (P : Poly n) (e : Block n false →₀ ℕ)
    (he : e (seventh hn) = 6*p+3) :
    slice e (leading hn p (particleMonomial n*P)) =
      ordinarySlice (by omega : 3 ≤ n) p e P := by
  ext d
  rw [slice_coeff,leading_coeff, ordinarySlice,slice_coeff,splitPoly_coeff,coeff_component,
    fullExp_six_degree]
  simp only [he, true_and, sixDegree]

theorem delta_part :
    let H := outerPart hn 6 (externalLeading n)
    H ≠ 0 ∧
      splitPoly (by omega : 3 ≤ n) (component (orderedDegree 7) 21
        (component (orderedDegree 6) 15 (orderedVandermonde n))) =
        C H * MvPolynomial.map C delta6 := by
  let V := component (orderedDegree 6) 15 (orderedVandermonde n)
  let H := outerPart hn 6 (externalLeading n)
  have hh : splitPoly (by omega : 3 ≤ n) (component (orderedDegree 7) 21 V) =
      C H * MvPolynomial.map C delta6 := by
    ext d e
    have h6 := congrArg (fun R : Nested n => coeff e (coeff d R))
      (splitPoly_leadingDelta (by omega : 3 ≤ n))
    dsimp only at h6
    rw [splitPoly_coeff, mul_comm, coeff_C_mul,coeff_map, mul_comm,coeff_C_mul] at h6
    rw [splitPoly_coeff,coeff_component, full_degree_seven hn,coeff_C_mul, coeff_map,
      mul_comm H,coeff_C_mul, outerPart_coeff, mul_ite, mul_zero, ← h6]
    unfold V
    rw [coeff_component,fullExp_six_degree]
    split_ifs <;> first | rfl | omega
  refine ⟨?_,hh⟩
  intro hz
  obtain ⟨d,hd,he⟩ := (vander_both hn).2
  change H = 0 at hz
  rw [hz,map_zero,zero_mul] at hh
  have he' := (splitPoly (by omega : 3 ≤ n)).injective (hh.trans (map_zero _).symm)
  have hc := coeff_component (orderedDegree 7) 21 V d
  rw [he',coeff_zero,if_pos he] at hc
  exact hd hc.symm

end FQHEResearch.PairedH04
