import FQHEResearch.JainA03PhysicalCusp

open scoped BigOperators
namespace FQHEResearch.JainA01SixBoundary
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainOriginalSixConstraint
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixEndpointNative
open FQHEResearch.JainPhysicalCalibration
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainRDFluxInvariant
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainCuspNormal
open Polynomial

def noSpectator : Block 3 false→ℕ := fun _=>0

theorem aij_six (p : ℕ) (P : Poly 3) (m : Block 3 false→ℕ) (a b : Bool) :
    aij (by decide : 3≤3) p P m a b=coeff6 p P a b := by
  have he : combineOutput (by decide : 3≤3)
      (fun i=>eq16Six p a b (endpointColFrame i)) m=eq16Six p a b := by
    funext c
    rcases c with ⟨i,d⟩
    fin_cases i <;> cases d <;> rfl
  unfold aij coeff6
  rw [he]

/-- Literal N=6 Eq19 on the *same* measured W coordinates,
including boundary-forbidden a00 and a10. -/
theorem six_measure_values (p q : ℕ) (hp : 0<p) (m : Block 3 false→ℕ) :
    let x:=physicalParameter q
    let f:=stateVec 0 p q
    measureA 0 p m f=0 ∧
    measureB 0 p m f=x^2 ∧
    measureC 0 p m f=8-12*x := by
  dsimp only
  let P:=commonP 0 p q
  have hQ:=nativeResidual_spec 0 (q+1)
  have h00 : coeff6 p P false false=0 := coeff6_forbidden p (q+1) hp (by omega) _ hQ false
  have h01 : coeff6 p P false true=rootCoeff 1 p P:=coeff6_root p hp P
  have hne : rootCoeff 1 p P≠0:=actual_any_target_root_ne 0 p (q+1) hp (by omega) _ hQ
  have hD:=actual_raw_normalized 0 p (q+1) hp (by omega) (nativeResidual 0 (q+1)) hQ (oneWord true)
  change (parameter ((q+1:ℕ):ℝ))^2*(actualRDCoeff 1 p P
    (JainA04Original.extendWord (oneWord true))/rootCoeff 1 p P)=_ at hD
  rw [coeff6_R_D p hp,raw_one_D] at hD
  have hB : normScale 0 p q*coeff6 p P false true=(parameter ((q+1:ℕ):ℝ))^2 := by
    rw [h01]
    unfold normScale
    change (parameter ((q+1:ℕ):ℝ))^2/rootCoeff 1 p P*rootCoeff 1 p P=_
    field_simp [hne]
  have hC : normScale 0 p q*(coeff6 p P true true+((p:ℝ)+1)*coeff6 p P false true)=
      8-12*parameter ((q+1:ℕ):ℝ) := by
    unfold normScale
    change (parameter ((q+1:ℕ):ℝ))^2/rootCoeff 1 p P*
      (coeff6 p P true true+((p:ℝ)+1)*coeff6 p P false true)=_
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact hD
  have hc (a b : Bool) : coeffW 0 p m a b (stateVec 0 p q)=
      ((normScale 0 p q*coeff6 p P a b:ℝ):ℂ) := by
    rw [coeffW_value,aij_six]
  refine ⟨?_,?_,?_⟩
  · rw [measureA,hc,h00,mul_zero]
    simp
  · unfold measureB measureA
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hc,h00,mul_zero,
      Complex.ofReal_zero,add_zero]
    rw [hB,Complex.ofReal_pow,physicalParameter_eq]
  · unfold measureC measureA
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hc,h00,
      mul_zero,Complex.ofReal_zero,sub_zero]
    have h:=congrArg (fun x:ℝ=>(x:ℂ)) hC
    rw [← physicalParameter_eq]
    push_cast at h ⊢
    linear_combination h

noncomputable def sixCuspTest (p : ℕ) : Polynomial ℂ :=
  let t:=physicalParameter (p-1)
  C (12*t-8)*X^2+C (t^2)*(8-12*X)

/-- N6 Eq29 is the single physical direction; no external
particles, and no use of an empty internal prefix word. -/
theorem six_cusp_section_eq (p : ℕ) (hp : 0<p) :
    (measuredSection 0 p hp (targetMeasure 0 p noSpectator)).val=sixCuspTest p := by
  apply section_unique_values
  intro q
  rw [measuredSection_eval]
  obtain ⟨hA,hB,hC⟩:=six_measure_values p q hp noSpectator
  unfold targetMeasure
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hA,hB,hC]
  simp [sixCuspTest]

theorem sixCuspTest_zero (p : ℕ) :
    (sixCuspTest p).eval 0=8*(physicalParameter (p-1))^2 := by
  simp [sixCuspTest]
  ring

end FQHEResearch.JainA01SixBoundary
