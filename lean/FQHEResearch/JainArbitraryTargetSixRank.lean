import FQHEResearch.JainCommonDirectionDivisibility

open MvPolynomial
namespace FQHEResearch.JainArbitraryTargetSixRank
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixNestedNativeRank
open FQHEResearch.JainSixNestedDelta
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainSixSlice
open FQHEResearch.JainCalibrationSlices
open FQHEResearch.JainEndpointSliceRank
open FQHEResearch.JainActualLocalFunctional
open FQHEResearch.JainCommonDirectionDivisibility
open FQHEResearch.JainLocalRankTransfer
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainOrderedParticle

theorem endpoint_outer_exp_zero (e : Block 3 false→₀ℕ) : e=0 := by
  ext i
  have h := i.prop
  have hi := i.val.1.isLt
  simp [sixCols] at h

/-- The actual nested native rank holds for ALL n≥3. In the
endpoint case the outside polynomial ring consists only of
constants, with every exponent identically zero. -/
theorem nested_native_rank_all (n q : ℕ) (hn : 3≤n) (hq : 0<q) :
    ∃ A B : ExtPoly n,
      splitPoly hn
        (component (orderedDegree 6) (sixDegree q) (shiftedProjectedPolynomial n q (physicalM n q)))=
      MvPolynomial.C A*MvPolynomial.map MvPolynomial.C (directionPoly q 1 0)+
        MvPolynomial.C B*MvPolynomial.map MvPolynomial.C (directionPoly q 0 1) := by
  by_cases h : n=3
  · subst n
    obtain ⟨a,b,hab⟩ := endpoint_native_slice_rank q
    unfold ordinarySlice at hab
    rw [← shifted_eq_particleMonomial_mul] at hab
    refine ⟨MvPolynomial.C a,MvPolynomial.C b,?_⟩
    apply MvPolynomial.ext
    intro d
    apply MvPolynomial.ext
    intro e
    rw [endpoint_outer_exp_zero e]
    have hh := congrArg (MvPolynomial.coeff d) hab
    rw [slice_coeff] at hh
    simp only [MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map]
    simpa [sixDegree,MvPolynomial.coeff_smul,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_C,
      smul_eq_mul] using hh
  · exact nested_native_rank n q (by omega) (by omega)

/-- Arbitrary target p near-cusp physical rank. The same two
residual directions U₀,V₀ work for EVERY n≥3 and exterior
exponent, because the actual native common directions have
already been proved divisible by the common inner power. -/
theorem arbitrary_target_six_rank (q : ℕ) (hq : 0<q) :
    ∃ U₀ V₀ : LocalPoly,∀ (n p : ℕ) (hn : 3≤n) (hp : 0<p)
      (Q : Poly n),
      Q≠0 →
      unshiftedProjectedPolynomial n q (physicalM n q)=(orderedVandermonde n)^(q-1)*Q →
      ∃ A B : ExtPoly n,
        splitPoly hn (component (orderedDegree 6) (15*p+9)
          (particleMonomial n*((orderedVandermonde n)^(p-1)*Q)))=
        MvPolynomial.C A*MvPolynomial.map MvPolynomial.C (delta6^(p-1)*U₀)+
          MvPolynomial.C B*MvPolynomial.map MvPolynomial.C (delta6^(p-1)*V₀) := by
  obtain ⟨U₀,V₀,hU,hV⟩ := common_directions_divisible q hq
  refine ⟨U₀,V₀,?_⟩
  intro n p hn hp Q hQne hQ
  letI : NoZeroDivisors (ExtPoly n) := extPoly_noZeroDivisors n
  letI : IsDomain (ExtPoly n) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  obtain ⟨A,B,hAB⟩ := nested_native_rank_all n q hn hq
  have hdiv := shifted_quotient n q Q hQ
  rw [hdiv] at hAB
  change splitPoly hn (component (orderedDegree 6) (15*q+9)
    ((orderedVandermonde n)^(q-1)*(particleMonomial n*Q)))=_ at hAB
  rw [nested_target_leading n q q hn hq hq _ (actual_shifted_Q_ne Q hQne) hdiv] at hAB
  obtain ⟨A',B',h'⟩ := arbitrary_inner_remultiply
    (MvPolynomial.C : ℝ→+*ExtPoly n) (MvPolynomial.C_injective _ _)
    ((externalLeading n)^(q-1)) A B (pow_ne_zero _ (externalLeading_ne n))
    (delta6^(q-1)) (delta6^(p-1)) _ _ U₀ V₀ (pow_ne_zero _ delta6_ne) hU hV _ hAB
  refine ⟨(externalLeading n)^(p-1)*A',(externalLeading n)^(p-1)*B',?_⟩
  rw [show particleMonomial n*((orderedVandermonde n)^(p-1)*Q)=
      (orderedVandermonde n)^(p-1)*(particleMonomial n*Q) by ring,
    nested_target_leading n p q hn hp hq _ (actual_shifted_Q_ne Q hQne) hdiv,h',map_mul,map_mul]
  simp only [map_mul]
  ring

/-- Actual arbitrary-p slices belong to one common six-variable
two-direction span, including the genuine N6 boundary. -/
theorem arbitrary_target_slice_rank (q : ℕ) (hq : 0<q) :
    ∃ U₀ V₀ : LocalPoly,∀ (n p : ℕ) (hn : 3≤n) (hp : 0<p)
      (Q : Poly n),
      Q≠0 →
      unshiftedProjectedPolynomial n q (physicalM n q)=(orderedVandermonde n)^(q-1)*Q →
      ∀ e : Block n false→₀ℕ,∃ a b : ℝ,
        ordinarySlice hn p e ((orderedVandermonde n)^(p-1)*Q)=
        a•(delta6^(p-1)*U₀)+b•(delta6^(p-1)*V₀) := by
  obtain ⟨U₀,V₀,h⟩ := arbitrary_target_six_rank q hq
  refine ⟨U₀,V₀,?_⟩
  intro n p hn hp Q hQne hQ e
  obtain ⟨A,B,hAB⟩ := h n p hn hp Q hQne hQ
  exact ⟨_,_,slice_rank e _ A B _ _ hAB⟩

end FQHEResearch.JainArbitraryTargetSixRank
