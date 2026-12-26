import FQHEResearch.JainArbitraryTargetSixRank
import FQHEResearch.JainActualCalibrationMeasurements

open MvPolynomial
namespace FQHEResearch.JainOriginalSixConstraint
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixNestedNativeRank
open FQHEResearch.JainSixNestedDelta
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainSixEndpointNative
open FQHEResearch.JainSixSlice
open FQHEResearch.JainCalibrationSlices
open FQHEResearch.JainActualLocalFunctional
open FQHEResearch.JainActualCalibrationMeasurements
open FQHEResearch.JainPhysicalCalibration
open FQHEResearch.JainCommonDirectionDivisibility
open FQHEResearch.JainArbitraryTargetSixRank
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainSixNativeRank

/-- Original Eq16 labeled ordinary coefficient for an arbitrary
actual spectator exponent tuple, retaining every physical particle. -/
noncomputable def aij {n : ℕ} (hn : 3≤n) (p : ℕ) (P : Poly n)
    (m : Block n false→ℕ) (a b : Bool) : ℝ :=
  MvPolynomial.coeff (exponentVector
    (combineOutput hn (fun i=>eq16Six p a b (endpointColFrame i)) m)) P

noncomputable def shiftedSpectator {n : ℕ} (m : Block n false→ℕ) : Block n false→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i=>m i+1)

theorem physical_slice_coeff {n : ℕ} (hn : 3≤n) (p : ℕ) (hp : 0<p)
    (P : Poly n) (m : Block n false→ℕ) (a b : Bool) :
    MvPolynomial.coeff (shifted16 p a b) (ordinarySlice hn p (shiftedSpectator m) P)=aij hn p P m a b := by
  let z := combineOutput hn (fun i=>eq16Six p a b (endpointColFrame i)) m
  let d := exponentVector (fun c=>z c+1)
  have hI : innerExp hn d=shifted16 p a b := by
    ext i
    change z (insideFrame hn i).val+1=eq16Six p a b (endpointColFrame i)+1
    rw [show z (insideFrame hn i).val=eq16Six p a b (endpointColFrame i) from
      congrFun (combine_inside hn (fun i=>eq16Six p a b (endpointColFrame i)) m) i]
  have hO : outerExp d=shiftedSpectator m := by
    ext i
    change z i.val+1=m i+1
    simp [z,combineOutput,i.prop]
  have hF : fullExp hn (shifted16 p a b) (shiftedSpectator m)=d := by
    rw [← hI,← hO,full_splitExp]
  unfold ordinarySlice
  rw [slice_coeff,splitPoly_coeff,coeff_component,fullExp_six_degree,shifted16_degree p hp,
    if_pos rfl,hF]
  exact coeff_particle_shift z P

/-- Actual original physical Eq18 and Eq21 for EVERY arbitrary
positive target p, underlying CF parameter q, n≥3, and full
ordinary labeled spectator exponent tuple. No assumed physical
rank, spectator independence, or abstract transfer identity. -/
theorem physical_six_constraint (n p q : ℕ) (hn : 3≤n) (hp : 0<p) (hq : 0<q)
    (Q : Poly n) (hQne : Q≠0)
    (hQ : unshiftedProjectedPolynomial n q (physicalM n q)=(orderedVandermonde n)^(q-1)*Q)
    (m : Block n false→ℕ) :
    let P := (orderedVandermonde n)^(p-1)*Q
    let z00 := aij hn p P m false false
    let z01 := aij hn p P m false true
    let z10 := aij hn p P m true false
    let z11 := aij hn p P m true true
    z10+((p:ℝ)+1)*z00= -4*z00 ∧
      dot3 (normal (parameter (q:ℝ)))
        (z00,z01+((p:ℝ)+1)*z00,z11+((p:ℝ)+1)*z01-4*((p:ℝ)+1)*z00)=0 := by
  let x := parameter (q:ℝ)
  have hx : x≠0 := by unfold x parameter; positivity
  obtain ⟨Q3,h3ne,h3⟩ := actual_ordinary_quotient_exists 3 q (by decide) hq
  obtain ⟨Q4,h4ne,h4⟩ := actual_ordinary_quotient_exists 4 q (by decide) hq
  obtain ⟨U₀,V₀,h⟩ := arbitrary_target_slice_rank q hq
  let U := delta6^(p-1)*U₀
  let V := delta6^(p-1)*V₀
  let P := (orderedVandermonde n)^(p-1)*Q
  let u := ordinarySlice (by decide : 3≤3) p 0 ((orderedVandermonde 3)^(p-1)*Q3)
  let v := ordinarySlice (by decide : 3≤4) p (spectator8 p) ((orderedVandermonde 4)^(p-1)*Q4)
  let F := ordinarySlice hn p (shiftedSpectator m) P
  obtain ⟨a,b,hu⟩ := h 3 p (by decide) hp Q3 h3ne h3 0
  obtain ⟨c,d,hv⟩ := h 4 p (by decide) hp Q4 h4ne h4 (spectator8 p)
  obtain ⟨r,s,hF⟩ := h n p hn hp Q hQne hQ (shiftedSpectator m)
  change u=a•U+b•V at hu
  change v=c•U+d•V at hv
  change F=r•U+s•V at hF
  obtain ⟨hku,huA,huB,huC,huE⟩ := calibration6_measurements p q hp hq Q3 h3
  obtain ⟨hkv,hvA,hvB,hvC,hvE⟩ := calibration8_measurements p q hp hq Q4 h4
  obtain ⟨he,hl⟩ := calibration_closes_functionals p x _ _ hx hku hkv U V u v F a b c d r s
    hu hv hF huA huB huC hvA hvB hvC huE hvE
  have hc (a b : Bool) : MvPolynomial.coeff (shifted16 p a b) F=aij hn p P m a b :=
    physical_slice_coeff hn p hp P m a b
  dsimp only
  change _ ∧ _
  constructor
  · simpa [E,A,coeffL,hc,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using he
  · change dot3 (normal x)
      (aij hn p P m false false,aij hn p P m false true+((p:ℝ)+1)*aij hn p P m false false,
        aij hn p P m true true+((p:ℝ)+1)*aij hn p P m false true-4*((p:ℝ)+1)*aij hn p P m false false)=0
    have hcL (a b : Bool) : coeffL (shifted16 p a b) F=aij hn p P m a b := by
      change MvPolynomial.coeff (shifted16 p a b) F=aij hn p P m a b
      exact hc a b
    simpa only [L,A,B,JainActualLocalFunctional.C,dot3,normal,Prod.fst,Prod.snd,hcL,
      LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] using hl

/-- Eq22 literal original Jain (p=q) polynomial-coefficient
constraint, and Eq18 E=-4A, with every spectator tuple quantified.
The quotient existence is a proved theorem, not an input. -/
theorem physical_Jain_eq22 (n p : ℕ) (hn : 3≤n) (hp : 0<p)
    (m : Block n false→ℕ) :
    let P := unshiftedProjectedPolynomial n p (physicalM n p)
    let z00 := aij hn p P m false false
    let z01 := aij hn p P m false true
    let z10 := aij hn p P m true false
    let z11 := aij hn p P m true true
    z10+((p:ℝ)+1)*z00= -4*z00 ∧
      (3*(p:ℝ)+1)^2*z11+(9*(p:ℝ)^3+43*(p:ℝ)^2+19*(p:ℝ)+1)*z01
        -4*((p:ℝ)-1)^2*(2*(p:ℝ)+1)*z00=0 := by
  obtain ⟨Q,hQne,hQ⟩ := actual_ordinary_quotient_exists n p hn hp
  have h := physical_six_constraint n p p hn hp hp Q hQne hQ m
  dsimp only at h ⊢
  rw [← hQ] at h
  refine ⟨h.1,?_⟩
  have h22 := normal_physical_coefficients (p:ℝ)
    (aij hn p (unshiftedProjectedPolynomial n p (physicalM n p)) m false false)
    (aij hn p (unshiftedProjectedPolynomial n p (physicalM n p)) m false true)
    (aij hn p (unshiftedProjectedPolynomial n p (physicalM n p)) m true true) (by positivity)
  change _ = _ at h22
  have hnorm := h.2
  unfold parameter at hnorm
  rw [← h22,hnorm,mul_zero]

end FQHEResearch.JainOriginalSixConstraint
