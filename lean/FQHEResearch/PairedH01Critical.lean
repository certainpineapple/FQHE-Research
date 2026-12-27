import FQHEResearch.PairedH01Spectators

open scoped BigOperators
namespace FQHEResearch.PairedH01
open Polynomial
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainA01PhysicalSpectatorRows
open FQHEResearch.JainA01SpectatorTestSections
open FQHEResearch.JainA01SpectatorSplit
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainCuspShiftedPowers
open FQHEResearch.JainPhysicalCurveProbes
open FQHEResearch.JainCurveProbeWords
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainRDNativeRows
open FQHEResearch.JainLocalTransfer

noncomputable def critical : Parameter := some (2/3)

def secondProbe (r j : ℕ) (hj : 2+2*j ≤ r) : Fin r → Bool :=
  wordOfList (true :: probeWord j (r-2-2*j)) (by rw [List.length_cons, probeWord_length]; omega)

/-- At the exceptional direction the middle prefix has weight zero.
The other two are R R D R and D D D R, with the same suffix. -/
theorem second_raw (x : ℝ) (r j : ℕ) (hj : 2+2*j ≤ r) :
    rawRow x (prefixWord false false (secondProbe r j hj)) =
      -(x+2)*x^2*(-(x+2))^j ∧
    rawRow x (prefixWord true true (secondProbe r j hj)) =
      -32*x^2*(-(x+2))^j := by
  unfold secondProbe
  rw [raw_prefix_list, raw_prefix_list]
  have h (a : Bool) :
      rawList x (a::a::true::probeWord j (r-2-2*j)) =
      (rdListRows x [a,a,true,false] (x,2-x)).1 * (-(x+2))^j * x := by
    change rawList x ([a,a,true,false] ++ drBlocks j ++ List.replicate (r-2-2*j) false) = _
    unfold rawList
    rw [rdListRows_append, rdListRows_append]
    have hz : (rdListRows x [a,a,true,false] (x,2-x)).2 = 0 := by
      simp [rdListRows, rdRowStep]
    generalize rdListRows x [a,a,true,false] (x,2-x) = z at hz ⊢
    rw [show z = (z.1,0) from Prod.ext rfl hz, rdListRows_DR, rdListRows_R_fill]
    simp
  rw [h,h]
  constructor <;> simp [rdListRows, rdRowStep] <;> ring

noncomputable def criticalFactor : ℂ[X] :=
  C (16/3) * (X-C (2/3)) * X^2

theorem critical_section (r p j : ℕ) (hp : 0 < p) (hj : 2+2*j ≤ r) :
    sectionMap (r+1) p hp (weighted r p critical (secondProbe r j hj)) =
      criticalFactor * T^j := by
  apply section_unique_values
  intro q
  rw [section_eval, weighted_value r p q hp]
  obtain ⟨ha,hc⟩ := second_raw (parameter ((q+1:ℕ):ℝ)) r j hj
  rw [ha,hc,show beta critical = 0 by norm_num [beta, critical], zero_mul, add_zero]
  push_cast
  have he : (parameter ((q:ℝ)+1):ℂ) = physicalParameter q := by
    simpa only [Nat.cast_add, Nat.cast_one] using physicalParameter_eq q
  rw [he]
  simp only [criticalFactor, critical, alpha, gamma, eval_mul, eval_C, eval_pow, eval_sub, T,
    eval_X]
  ring

theorem criticalFactor_ne : criticalFactor ≠ 0 :=
  mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (by norm_num)) (X_sub_C_ne_zero _))
    (pow_ne_zero _ X_ne_zero)

theorem ordinaryFactor_ne (t : Parameter) (ht : t ≠ critical) : ordinaryFactor t ≠ 0 := by
  cases t with
  | none => exact mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ X_ne_zero)
  | some t =>
    have hb : 12*t-8 ≠ 0 := by
      intro he
      exact ht (congrArg some (show t = 2/3 by linear_combination (1/12:ℂ)*he))
    have hn : C t - X ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (X_sub_C_ne_zero _)))
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hb) hn) (pow_ne_zero _ X_ne_zero)

end FQHEResearch.PairedH01
