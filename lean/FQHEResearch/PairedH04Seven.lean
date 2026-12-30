import FQHEResearch.PairedH04Samples

open scoped BigOperators
namespace FQHEResearch.PairedH04
open FQHEResearch.PairedH01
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
open FQHEResearch.JainRDInternalCoordinates

open Polynomial

/-- Ordinary exponents after the first six labels. For k = 0 this
index type is empty, exactly the case without seven-body contacts. -/
structure Seven (k p : ℕ) where
  hk : 1 ≤ k
  m : Block (k+3) false → ℕ
  next : m (seventh (by omega : 4 ≤ k+3)) = 6*p+2

variable {k p : ℕ} (hp : 0 < p) (s : Seven k p)

include hp in
theorem seven_coordinate (w : W k p) :
    measureC k p s.m w = 12 * measureA k p s.m w := by
  have he : measureC k p s.m = (12:ℂ) • measureA k p s.m := by
    apply measuredLinear_injective k p hp
    apply Subtype.ext
    apply section_unique_values
    intro q
    change (sectionMap k p hp (measureC k p s.m)).eval _ =
      (sectionMap k p hp ((12:ℂ) • measureA k p s.m)).eval _
    rw [section_eval,section_eval,LinearMap.smul_apply,smul_eq_mul]
    obtain ⟨x,y,h⟩ := sample_span p q hp
    have hy := calibrate p q hp x y (h 2 (by decide))
    obtain ⟨a,ha,hc⟩ := h k s.hk s.m s.next
    rw [ha,hc,hy]
    ring
  rw [he,LinearMap.smul_apply,smul_eq_mul]

include hp in
/-- The relation 3b+c=0 of Appendix Seven, using the H01
electronic DR and DD coordinates on the lowest seventh power. -/
theorem three_b_plus_c (w : W k p) :
    3 * prefixCoeff k p s.m true false w + prefixCoeff k p s.m true true w = 0 := by
  obtain ⟨_,_,hb,hc⟩ := prefix_coordinates k p hp s.m w
  rw [hb,hc,seven_coordinate hp s]
  ring

/-- B_t in the electronic chart. Here a = RD + RR and c = DD. -/
noncomputable def sevenRow (t : ℂ) : Module.Dual ℂ (W k p) :=
  (12:ℂ) • (measureB k p s.m + measureA k p s.m) + (t+1) • measureC k p s.m

include hp in
theorem seven_factor (w : W k p) (t : ℂ) :
    row k p (some t) s.m w = (t-2/3) * sevenRow s t w := by
  simp only [row,alpha,beta,gamma,sevenRow,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,seven_coordinate hp s]
  ring

include hp in
theorem seven_automatic (t : ℂ) (ht : t ≠ 2/3) (w : W k p)
    (hw : w ∈ kernel k p (some t)) : sevenRow s t w = 0 := by
  have h := (kernel_iff _ _ _ _).mp hw s.m
  rw [seven_factor hp s] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ht)

theorem seven_regular (t : ℂ) :
    sevenRow s t (regular k p hp (some t)) = 0 := by
  let A := sectionMap k p hp (measureA k p s.m)
  let B := sectionMap k p hp (measureB k p s.m)
  let D := sectionMap k p hp (measureC k p s.m)
  let F := C 12 * (B + A) + (X + 1) * D
  have he (u : ℂ) : sevenRow s u (regular k p hp (some u)) = F.eval u := by
    simp only [sevenRow,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,regular_apply,
      F,A,B,D,eval_add,eval_mul,eval_X,eval_one,eval_C]
    rfl
  have hz : (X-C (2/3) : ℂ[X])*F = 0 := by
    apply section_unique_values
    intro q
    rw [eval_mul,eval_sub,eval_X,eval_C,← he,← seven_factor hp s,eval_zero]
    exact (kernel_iff _ _ _ _).mp (regular_mem k p hp _) s.m
  rw [he,(mul_eq_zero.mp hz).resolve_left (X_sub_C_ne_zero _),eval_zero]

end FQHEResearch.PairedH04
