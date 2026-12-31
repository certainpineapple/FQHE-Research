import FQHEResearch.JainJK02MatchingInterpolation
import Mathlib.Tactic.Push

open scoped BigOperators
namespace FQHEResearch.JainJK02MatchingRegular
open MvPolynomial JainA02RelativeIdeal JainA02PhysicalDelta JainA02Eq14Factors
open JainJK02VandermondeRead JainJK02MatchingInterpolation JainJK02MatchingDeterminant
open JainJK02Curve JainA02ActualCurve JainActualPartial

/-- Non-injective configurations lie on the actual Vandermonde
zero locus, not on an artificially enlarged exclusion. -/
theorem delta_eval_zero_of_noninjective {N : ℕ} (z : Fin (N+1)→ℂ)
    (hz : ¬Function.Injective z) : eval z (Delta N)=0 := by
  classical
  unfold Function.Injective at hz
  push_neg at hz
  obtain ⟨i,j,he,hne⟩:=hz
  rw [deltaValue_product]
  rcases lt_or_gt_of_ne hne with h|h
  · let e : Edge N := ⟨(i,j),h⟩
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    change z j-z i=0
    rw [he,sub_self]
  · let e : Edge N := ⟨(j,i),h⟩
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    change z i-z j=0
    rw [he,sub_self]

/-- A polynomial is determined by its values on distinct
coordinate tuples. Multiplication by actual Delta extends
the equality to all tuples; ordinary polynomial funext and
Delta≠0 then give uniqueness. -/
theorem distinct_eval_ext {N : ℕ} (F G : P N)
    (h : ∀ z : Fin (N+1)→ℂ,Function.Injective z→eval z F=eval z G) : F=G := by
  have he : Delta N*(F-G)=0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul,map_sub,map_zero]
    by_cases hz : Function.Injective z
    · rw [h z hz,sub_self,mul_zero]
    · rw [delta_eval_zero_of_noninjective z hz,zero_mul]
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Delta_ne N))

/-- The actual polynomial curve is the unique regular extension
of the literal matching expression for every complex parameter.
This proves apparent pole cancellation without assuming it. -/
theorem literal_matching_regular_unique (k p : ℕ) (hp : 0<p) (x : ℂ) :
    ∃! F : P (2*(k+2)+1),∀ z : Fin (2*(k+2)+2)→ℂ,Function.Injective z→
      eval z F=(eval z (Delta (2*(k+2)+1)))^p*matchingSum (x-3) z := by
  let F := particleComplexEquiv (k+2) (curveState k p hp x).val
  refine ⟨F,fun z hz=>curve_matching k p hp x z hz,?_⟩
  intro G hG
  apply distinct_eval_ext
  intro z hz
  change eval z G=eval z (particleComplexEquiv (k+2) (curveState k p hp x).val)
  rw [hG z hz,curve_matching k p hp x z hz]

end FQHEResearch.JainJK02MatchingRegular
