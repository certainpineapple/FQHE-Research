import FQHEResearch.PairedH01Curve

open scoped BigOperators
namespace FQHEResearch.PairedH01
open Polynomial
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainCuspNormal

noncomputable def alpha : Parameter → ℂ
  | some t => 16*(t-1)
  | none => 0

noncomputable def beta : Parameter → ℂ
  | some t => 12*t-8
  | none => 0

noncomputable def gamma : Parameter → ℂ
  | some t => t^2
  | none => 1

/-- Change of coordinates (K.7), (K.11) for the projective row. -/
theorem homogeneous_row (u v a b c : ℂ) :
    v^2*(-8*a+2*b) + u*v*(12*a-b) + u^2*c =
    16*v*(u-v)*(-b/4) + 4*v*(3*u-2*v)*(a+b/4) + u^2*c := by ring

/-- The three amplitudes are actual electronic Eq16 coefficients on W,
with E = -4 A already incorporated in measureC. -/
noncomputable def row (k p : ℕ) (t : Parameter) (m : Block (k+3) false → ℕ) :
    Module.Dual ℂ (W k p) :=
  alpha t • measureA k p m + beta t • measureB k p m + gamma t • measureC k p m

noncomputable def kernel (k p : ℕ) (t : Parameter) : Submodule ℂ (W k p) :=
  ⨅ m, LinearMap.ker (row k p t m)

theorem kernel_iff (k p : ℕ) (t : Parameter) (w : W k p) :
    w ∈ kernel k p t ↔ ∀ m, row k p t m w = 0 := by
  simp only [kernel, Submodule.mem_iInf, LinearMap.mem_ker]

theorem jain_row (k p : ℕ) (m : Block (k+3) false → ℕ) :
    row k p (some (physicalParameter (p-1))) m = targetMeasure k p m := rfl

private theorem normal_top (d : ℕ) (A B D : ℂ[X])
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d)
    (h : normalPolynomial A B D = 0) : D.coeff d = 0 := by
  let g := 16*(X-1)*A+(12*X-8)*B
  have hl : (16*(X-1) : ℂ[X]).natDegree ≤ 1 := by
    apply le_trans natDegree_mul_le
    have hs := natDegree_sub_le (X : ℂ[X]) 1
    simpa using hs
  have hr : (12*X-8 : ℂ[X]).natDegree ≤ 1 := by
    apply le_trans (natDegree_sub_le _ _)
    exact max_le (le_trans natDegree_mul_le (by simp)) (by simp)
  have hg : g.natDegree ≤ d+1 := by
    apply le_trans (natDegree_add_le _ _)
    exact max_le (natDegree_mul_le.trans ((Nat.add_le_add hl hA).trans (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add hr hB).trans (by omega)))
  change g + X^2*D = 0 at h
  have hc := congrArg (fun f : ℂ[X] => f.coeff (d+2)) h
  simpa only [coeff_add, coeff_eq_zero_of_natDegree_lt (show g.natDegree < d+2 by omega),
    zero_add, coeff_X_pow_mul, coeff_zero] using hc

theorem regular_mem (k p : ℕ) (hp : 0 < p) (t : Parameter) :
    regular k p hp t ∈ kernel k p t := by
  apply (kernel_iff _ _ _ _).mpr
  intro m
  have h := original_physical_normal_identity k p hp m
  unfold row
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, regular_apply]
  cases t with
  | some x =>
    have he := normalPolynomial_eval (sectionA k p hp m) (sectionB k p hp m)
      (sectionC k p hp m) x
    rw [h, eval_zero] at he
    exact he.symm
  | none =>
    simp only [alpha, beta, gamma, zero_mul, zero_add, one_mul]
    exact normal_top ((k+4)/2) _ _ _
      (measuredSection k p hp (measureA k p m)).prop.1
      (measuredSection k p hp (measureB k p m)).prop.1 h

end FQHEResearch.PairedH01
