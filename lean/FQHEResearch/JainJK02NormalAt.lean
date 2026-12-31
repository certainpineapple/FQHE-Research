import FQHEResearch.JainJK02Curve
import FQHEResearch.JainA01SpectatorTestSections
import FQHEResearch.JainA01SixBoundary

/-! JK02 varying six-body row, with physical exponent p fixed.
The coefficients match (A1:line), including the actual spectator
polynomial and no artificial change of flux with t. -/
open Polynomial
open scoped BigOperators
namespace FQHEResearch.JainJK02NormalAt
open JainJK02Curve JainA02ActualCurve JainA02OriginalEq4
open JainA03PhysicalCusp JainA01SpectatorSplit JainA01PhysicalSpectatorRows
open JainA01SpectatorTestSections JainA01SixBoundary
open JainSixVandermondeSplit JainCuspNormal JainCuspShiftedPowers
open JainLocalTransfer JainCurveProbeWords JainCalibrationActual JainRDNativeRows
open JainPhysicalCurveProbes

noncomputable def rowAt (k p : ℕ) (t : ℂ) (m : Block (k+3) false→ℕ) :
    W k p→ₗ[ℂ]ℂ :=
  (16*(t-1))•measureA k p m+(12*t-8)•measureB k p m+t^2•measureC k p m

theorem rowAt_section (k p : ℕ) (hp : 0<p) (t : ℂ)
    (m : Block (k+3) false→ℕ) :
    (measuredSection k p hp (rowAt k p t m)).val =
      C (16*(t-1))*sectionA k p hp m+
      C (12*t-8)*sectionB k p hp m+C (t^2)*sectionC k p hp m := by
  apply section_unique_values
  intro q
  rw [measuredSection_eval]
  unfold rowAt sectionA sectionB sectionC
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    eval_add,eval_mul,eval_C,measuredSection_eval]

theorem rowAt_curve_zero (k p : ℕ) (hp : 0<p) (t : ℂ)
    (m : Block (k+3) false→ℕ) :
    rowAt k p t m (curveState k p hp t)=0 := by
  rw [curveState_value]
  change (measuredSection k p hp (rowAt k p t m)).val.eval t=0
  rw [rowAt_section]
  have h := congrArg (fun P : Polynomial ℂ => P.eval t)
    (original_physical_normal_identity k p hp m)
  dsimp only at h
  rw [normalPolynomial_eval,eval_zero] at h
  simpa only [eval_add,eval_mul,eval_C] using h

noncomputable def weightedRowAt (r p : ℕ) (t : ℂ) (v : Fin r→Bool) :
    W (r+1) p→ₗ[ℂ]ℂ :=
  ∑ z : Fin r→Bool, (outerWeight p v z:ℂ)•rowAt (r+1) p t (spectatorExp p z)

theorem weightedRowAt_value (r p q : ℕ) (hp : 0<p) (t : ℂ)
    (v : Fin r→Bool) :
    let x := parameter ((q+1:ℕ):ℝ)
    weightedRowAt r p t v (stateVec (r+1) p q)=
      16*(t-1)*(rawRow x (prefixWord false false v):ℂ)+
      (12*t-8)*(rawRow x (prefixWord false true v):ℂ)+
      t^2*(rawRow x (prefixWord true true v):ℂ) := by
  dsimp only
  rw [← weightedPrefix_value r p q hp false false v,
    ← weightedPrefix_value r p q hp false true v,
    ← weightedPrefix_value r p q hp true true v]
  unfold weightedRowAt weightedPrefix
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [prefixCoeff_A,prefixCoeff_B,prefixCoeff_C_state (r+1) p q hp]
  unfold rowAt
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem weightedRowAt_kernel_section (r p j : ℕ) (hp : 0<p)
    (hj : 1+2*j≤r) (t : ℂ) :
    (measuredSection (r+1) p hp
      (weightedRowAt r p t (outerProbe r j hj))).val =
      C (12*t-8)*(C t-X)*X^2*T^j := by
  apply section_unique_values
  intro q
  rw [measuredSection_eval, weightedRowAt_value r p q hp]
  let x:=parameter ((q+1:ℕ):ℝ)
  have hA : rawRow x (prefixWord false false (outerProbe r j hj))=
      x^2*(-(x+2))^j := by
    unfold outerProbe; rw [raw_prefix_list]
    exact (Eq26_raw x j (r-1-2*j)).1
  have hB : rawRow x (prefixWord false true (outerProbe r j hj))=
      x^2*(-(x+2))^j*(-(x+2)) := by
    unfold outerProbe; rw [raw_prefix_list]
    exact (Eq26_raw x j (r-1-2*j)).2.1
  have hC : rawRow x (prefixWord true true (outerProbe r j hj))=
      x^2*(-(x+2))^j*12 := by
    unfold outerProbe; rw [raw_prefix_list]
    exact (Eq26_raw x j (r-1-2*j)).2.2
  change 16*(t-1)*((rawRow x _):ℂ)+(12*t-8)*((rawRow x _):ℂ)+
    t^2*((rawRow x _):ℂ)=_
  rw [hA,hB,hC]
  push_cast
  unfold x
  rw [physicalParameter_eq]
  simp only [T,eval_mul,eval_C,eval_sub,eval_X,eval_pow]
  rw [show (-2:ℂ)-physicalParameter q=-(physicalParameter q+2) by ring]
  ring

noncomputable def cuspAt (r : ℕ) (t : ℂ) : Polynomial ℂ :=
  C (16*(t-1)*(-2:ℂ)^r*((r:ℂ)+1)+
    (12*t-8)*(-2:ℂ)^(r+1)*((r:ℂ)+2))*X^2+
    C (t^2*(-2:ℂ)^(r+2))*(C (2*((r:ℂ)+4))*X-4)

theorem weightedRowAt_cusp_section (r p : ℕ) (hp : 0<p) (t : ℂ) :
    (measuredSection (r+1) p hp (weightedRowAt r p t (fun _=>true))).val =
      cuspAt r t := by
  apply section_unique_values
  intro q
  rw [measuredSection_eval,weightedRowAt_value r p q hp]
  rw [Eq28_RA,Eq28_RB,Eq28_RC]
  push_cast
  have hx : ((parameter ((q:ℝ)+1)):ℂ)=physicalParameter q := by
    simpa only [Nat.cast_add,Nat.cast_one] using physicalParameter_eq q
  rw [hx]
  simp [cuspAt]; ring

theorem cuspAt_zero (r : ℕ) (t : ℂ) :
    (cuspAt r t).eval 0 = -4*(-2:ℂ)^(r+2)*t^2 := by
  simp [cuspAt]; ring

noncomputable def sixCuspAt (t : ℂ) : Polynomial ℂ :=
  C (12*t-8)*X^2+C (t^2)*(8-12*X)

theorem sixRowAt_section (p : ℕ) (hp : 0<p) (t : ℂ) :
    (measuredSection 0 p hp (rowAt 0 p t noSpectator)).val=sixCuspAt t := by
  apply section_unique_values
  intro q
  rw [measuredSection_eval]
  obtain ⟨hA,hB,hC⟩:=six_measure_values p q hp noSpectator
  unfold rowAt
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hA,hB,hC]
  simp [sixCuspAt]

theorem sixCuspAt_zero (t : ℂ) : (sixCuspAt t).eval 0=8*t^2 := by
  simp [sixCuspAt]; ring

end FQHEResearch.JainJK02NormalAt
