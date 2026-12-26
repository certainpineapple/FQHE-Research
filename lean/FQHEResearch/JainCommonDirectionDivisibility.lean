import FQHEResearch.JainEndpointSliceRank
import FQHEResearch.JainActualCalibrationMeasurements
import FQHEResearch.JainSixNestedDelta
import FQHEResearch.JainActualVandermondeDivisibility

open MvPolynomial
namespace FQHEResearch.JainCommonDirectionDivisibility
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainActualVandermondeDivisibility
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixNestedNativeRank
open FQHEResearch.JainSixNestedDelta
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainSixSlice
open FQHEResearch.JainCalibrationSlices
open FQHEResearch.JainEndpointSliceRank
open FQHEResearch.JainActualCalibrationMeasurements
open FQHEResearch.JainActualLocalFunctional
open FQHEResearch.JainCalibrationBasis
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainOrderedParticle

theorem actual_ordinary_quotient_exists (n q : ℕ) (hn : 3≤n) (hq : 0<q) :
    ∃ Q : Poly n, Q≠0 ∧
      unshiftedProjectedPolynomial n q (physicalM n q)=(orderedVandermonde n)^(q-1)*Q := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  obtain ⟨Q,hQ⟩ := actual_unshifted_vandermonde_dvd (k+2) q (physicalM (k+3) q)
  refine ⟨Q,?_,hQ⟩
  intro hz
  have h := actual_any_target_root_ne k q q hq hq Q hQ
  simp [hz] at h

theorem shifted_quotient (n q : ℕ) (Q : Poly n)
    (hQ : unshiftedProjectedPolynomial n q (physicalM n q)=(orderedVandermonde n)^(q-1)*Q) :
    shiftedProjectedPolynomial n q (physicalM n q)=
      (orderedVandermonde n)^(q-1)*(particleMonomial n*Q) := by
  rw [shifted_eq_particleMonomial_mul,hQ]
  ring

theorem actual_shifted_Q_ne {n : ℕ} (Q : Poly n) (hQ : Q≠0) :
    particleMonomial n*Q≠0 := by
  letI : NoZeroDivisors (Poly n) :=
    inferInstance
  apply mul_ne_zero _ hQ
  unfold particleMonomial
  intro hz
  have h := congrArg (MvPolynomial.coeff (exponentVector (fun _ : Fin n×Bool=>1))) hz
  simpa [MvPolynomial.coeff_monomial] using h

/-- Every actual local slice at arbitrary target p is divisible
by the exact common local Vandermonde power, with explicit
quotient obtained from the physical residual polynomial. -/
theorem actual_slice_divisible (n p q : ℕ) (hn : 3≤n) (hp : 0<p) (hq : 0<q)
    (Q : Poly n) (hQne : Q≠0)
    (hQ : unshiftedProjectedPolynomial n q (physicalM n q)=(orderedVandermonde n)^(q-1)*Q)
    (e : Block n false→₀ℕ) :
    ∃ R : LocalPoly,ordinarySlice hn p e ((orderedVandermonde n)^(p-1)*Q)=delta6^(p-1)*R := by
  unfold ordinarySlice
  rw [show particleMonomial n*((orderedVandermonde n)^(p-1)*Q)=
      (orderedVandermonde n)^(p-1)*(particleMonomial n*Q) by ring,
    nested_target_leading n p q hn hp hq _ (actual_shifted_Q_ne Q hQne) (shifted_quotient n q Q hQ)]
  refine ⟨_,slice_inner_factor _ _ _ _⟩

/-- Native common Fredholm directions, originally defined as
whole actual signed permutation coefficient sums, both inherit
the exact inner factor from the two independent physical N6/N8
calibrations. This uses only the actual measured A/B determinant
and exact common-rank span, never a conjectured divisibility. -/
theorem common_directions_divisible (q : ℕ) (hq : 0<q) :
    ∃ U₀ V₀ : LocalPoly,
      directionPoly q 1 0=delta6^(q-1)*U₀ ∧ directionPoly q 0 1=delta6^(q-1)*V₀ := by
  obtain ⟨Q3,h3ne,h3⟩ := actual_ordinary_quotient_exists 3 q (by decide) hq
  obtain ⟨Q4,h4ne,h4⟩ := actual_ordinary_quotient_exists 4 q (by decide) hq
  let u := ordinarySlice (by decide : 3≤3) q 0
    (unshiftedProjectedPolynomial 3 q (physicalM 3 q))
  let v := ordinarySlice (by decide : 3≤4) q (spectator8 q)
    (unshiftedProjectedPolynomial 4 q (physicalM 4 q))
  let U := directionPoly q 1 0
  let V := directionPoly q 0 1
  obtain ⟨a,b,hu⟩ := endpoint_native_slice_rank q
  change u=a•U+b•V at hu
  obtain ⟨A',B',hv'⟩ := nested_native_rank 4 q (by decide) (by omega)
  have hv := slice_rank (spectator8 q) _ A' B' U V hv'
  change slice (spectator8 q) (splitPoly (by decide : 3≤4)
    (component (orderedDegree 6) (15*q+9) (shiftedProjectedPolynomial 4 q (physicalM 4 q))))=_ at hv
  rw [shifted_eq_particleMonomial_mul] at hv
  change v=(MvPolynomial.coeff (spectator8 q) A')•U+(MvPolynomial.coeff (spectator8 q) B')•V at hv
  obtain ⟨ku,huA,huB,_,_⟩ := calibration6_measurements q q hq hq Q3 h3
  obtain ⟨kv,hvA,_,_,_⟩ := calibration8_measurements q q hq hq Q4 h4
  rw [← h3] at ku huA huB
  rw [← h4] at kv hvA
  let x := parameter (q:ℝ)
  have hx : x≠0 := by unfold x parameter; positivity
  have hdet := calibrated_measurements_independent q x _ _ hx ku kv u v huA huB hvA
  have hs := actual_calibrations_span U V u v a b _ _ hu hv (A q) (B q) hdet
  obtain ⟨r,s,hr⟩ := hs 1 0
  obtain ⟨t,w,ht⟩ := hs 0 1
  simp only [one_smul,zero_smul,add_zero,zero_add] at hr ht
  obtain ⟨u₀,hu₀⟩ := actual_slice_divisible 3 q q (by decide) hq hq Q3 h3ne h3 0
  obtain ⟨v₀,hv₀⟩ := actual_slice_divisible 4 q q (by decide) hq hq Q4 h4ne h4 (spectator8 q)
  rw [← h3] at hu₀
  rw [← h4] at hv₀
  change u=delta6^(q-1)*u₀ at hu₀
  change v=delta6^(q-1)*v₀ at hv₀
  refine ⟨r•u₀+s•v₀,t•u₀+w•v₀,?_,?_⟩
  · change U=_
    rw [hr,hu₀,hv₀,mul_add,mul_smul_comm,mul_smul_comm]
  · change V=_
    rw [ht,hu₀,hv₀,mul_add,mul_smul_comm,mul_smul_comm]

end FQHEResearch.JainCommonDirectionDivisibility
