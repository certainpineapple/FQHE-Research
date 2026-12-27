import FQHEResearch.PairedH01Direction

open scoped BigOperators
namespace FQHEResearch.PairedH01
open Polynomial
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainA01PhysicalSpectatorRows
open FQHEResearch.JainRDInternalCoordinates

/-- The K.7 change of electronic coordinates uses true R,D operations.
In particular the relation D R = -4 R R holds on all of W. -/
theorem prefix_coordinates (k p : ℕ) (hp : 0 < p) (m : Block (k+3) false → ℕ) (w : W k p) :
    prefixCoeff k p m false false w = measureA k p m w ∧
    prefixCoeff k p m false true w = measureB k p m w ∧
    prefixCoeff k p m true false w = -4 * measureA k p m w ∧
    prefixCoeff k p m true true w = measureC k p m w := by
  refine ⟨prefixCoeff_A _ _ _ _, prefixCoeff_B _ _ _ _, ?_, ?_⟩
  · have he : measureE k p m = (-4:ℂ) • measureA k p m := by
      apply measuredLinear_injective k p hp
      apply Subtype.ext
      apply section_unique_values
      intro q
      change (sectionMap k p hp (measureE k p m)).eval _ =
        (sectionMap k p hp ((-4:ℂ) • measureA k p m)).eval _
      rw [section_eval, section_eval]
      simp only [LinearMap.smul_apply, smul_eq_mul]
      exact (actual_measures_normal k p q hp m).1
    have hw := LinearMap.congr_fun he w
    simp [prefixCoeff, measureE, measureA, localRD] at hw ⊢
    linear_combination hw
  · have he : prefixCoeff k p m true true = measureC k p m := by
      apply measuredLinear_injective k p hp
      apply Subtype.ext
      apply section_unique_values
      intro q
      change (sectionMap k p hp (prefixCoeff k p m true true)).eval _ =
        (sectionMap k p hp (measureC k p m)).eval _
      rw [section_eval, section_eval]
      exact prefixCoeff_C_state k p q hp m
    exact LinearMap.congr_fun he w

/-- The inverse change of variables in (K.7) reads a,b,c as
R D − D R/4, D R and D D, with the leftmost pair fixed. -/
noncomputable def projectiveRow (k p : ℕ) (m : Block (k+3) false → ℕ)
    (w : W k p) (u v : ℂ) : ℂ :=
  let b := prefixCoeff k p m true false w
  let a := prefixCoeff k p m false true w - b/4
  let c := prefixCoeff k p m true true w
  v^2*(-8*a+2*b) + u*v*(12*a-b) + u^2*c

theorem projectiveRow_eq (k p : ℕ) (hp : 0 < p) (m : Block (k+3) false → ℕ)
    (w : W k p) (u v : ℂ) :
    projectiveRow k p m w u v =
      16*v*(u-v)*measureA k p m w + 4*v*(3*u-2*v)*measureB k p m w + u^2*measureC k p m w := by
  obtain ⟨_,hB,hE,hC⟩ := prefix_coordinates k p hp m w
  unfold projectiveRow
  rw [hB,hE,hC]
  ring

noncomputable def chart (u v : ℂ) : Parameter := if v = 0 then none else some (u/v)

theorem projective_kernel (k p : ℕ) (hp : 0 < p) (w : W k p) (u v : ℂ)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    w ∈ kernel k p (chart u v) ↔ ∀ m, projectiveRow k p m w u v = 0 := by
  rw [kernel_iff]
  apply forall_congr'
  intro m
  rw [projectiveRow_eq k p hp]
  by_cases hv : v = 0
  · have hu : u ≠ 0 := huv.resolve_right (not_not.mpr hv)
    simp [chart, hv, row, alpha, beta, gamma, hu]
  · have he : v^2 * row k p (chart u v) m w =
        16*v*(u-v)*measureA k p m w + 4*v*(3*u-2*v)*measureB k p m w + u^2*measureC k p m w := by
      simp only [chart, if_neg hv, row, alpha, beta, gamma, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [← he, mul_eq_zero, or_iff_right (pow_ne_zero 2 hv)]

end FQHEResearch.PairedH01
