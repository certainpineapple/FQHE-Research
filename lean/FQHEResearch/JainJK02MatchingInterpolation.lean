import FQHEResearch.JainJK02NativeMatchingSample
import Mathlib.Algebra.MvPolynomial.Funext

open scoped BigOperators
namespace FQHEResearch.JainJK02MatchingInterpolation
open Polynomial JainJK02MatchingDeterminant JainJK02CanonicalMatchings
open JainJK02MatchingSets JainJK02NativeMatchingSample
open JainJK02Curve JainA02ActualCurve JainA02OriginalEq4 JainCuspNormal
open JainA02PhysicalDelta JainActualPartial

variable {t : ℕ}

attribute [local instance] Classical.propDecidable

/-- Literal finite matching polynomial at fixed distinct
particle coordinates, variable parameter t (called x here).
No degree bound is needed for the infinite value identity. -/
noncomputable def matchingPolynomial (z : Fin (2*t+2)→ℂ) : ℂ[X] :=
  ∑ T∈(canonicalEdges (2*t+1)).powerset,
    if disjointEndpoints T then
      (X-C 3)^T.card * C ((∏ e∈T,((z e.2-z e.1)⁻¹)^2)*(matchingMatrix z T).det)
      else 0

theorem matchingPolynomial_eval (z : Fin (2*t+2)→ℂ) (x : ℂ) :
    (matchingPolynomial z).eval x=matchingSum (x-3) z := by
  unfold matchingPolynomial matchingSum
  rw [eval_finset_sum]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : disjointEndpoints T
  · rw [if_pos h,if_pos h]
    simp [eval_mul,eval_pow,eval_sub] <;> ring
  · simp [h]

/-- Actual pointwise physical evaluation on W, with the same
particle equivalence and complex coefficients as the native
projection. -/
noncomputable def pointProbe (k p : ℕ) (z : Fin (2*(k+2)+2)→ℂ) : W k p→ₗ[ℂ]ℂ :=
  ((MvPolynomial.aeval z).toLinearMap).comp
    ((particleComplexEquiv (k+2)).toLinearMap.comp (W k p).subtype)

theorem pointProbe_value (k p : ℕ) (z : Fin (2*(k+2)+2)→ℂ) (f : W k p) :
    pointProbe k p z f=MvPolynomial.eval z (particleComplexEquiv (k+2) f.val) := by
  rfl

/-- Exact arbitrary complex-parameter identification with the
manuscript's literal matching expression at every distinct
physical coordinate tuple. This is an infinite polynomial
identity using the complete native-sample equality, not an
assumed interpolation family. -/
theorem curve_matching (k p : ℕ) (hp : 0<p) (x : ℂ)
    (z : Fin (2*(k+2)+2)→ℂ) (hz : Function.Injective z) :
    MvPolynomial.eval z (particleComplexEquiv (k+2) (curveState k p hp x).val)=
      (MvPolynomial.eval z (Delta (2*(k+2)+1)))^p*matchingSum (x-3) z := by
  let L:=pointProbe k p z
  have he : (original_Eq4_equiv k p hp L).val=
      C ((MvPolynomial.eval z (Delta (2*(k+2)+1)))^p)*matchingPolynomial z := by
    apply section_unique_values
    intro q
    rw [← curveState_value,eval_mul,eval_C,matchingPolynomial_eval]
    change MvPolynomial.eval z (particleComplexEquiv (k+2)
      (curveState k p hp (physicalParameter q)).val)=_
    have hparam : physicalParameter q-3=((q+1:ℕ):ℂ)⁻¹ := by
      unfold physicalParameter
      push_cast
      ring
    rw [hparam]
    exact curve_sample_matching k p q hp z hz
  change L (curveState k p hp x)=_
  rw [curveState_value,he,eval_mul,eval_C,matchingPolynomial_eval]

end FQHEResearch.JainJK02MatchingInterpolation
