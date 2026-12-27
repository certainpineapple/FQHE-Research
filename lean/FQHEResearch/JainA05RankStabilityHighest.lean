import FQHEResearch.JainA05RankStabilityPoints
import FQHEResearch.JainA02SingletRelative

/-! Paper I, §12. The highest-weight condition is sufficient to
apply the separation lemma on the zero-centre-of-mass section. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability
open JainA02CenteredCoordinates JainA02SingletRelative JainA02RelativeIdeal
open JainA02GlobalRaise

private theorem anchor_invariant {n : ℕ} (o : Fin (n+1)) (f : P n) :
    TranslationInvariant (uncenterMap Finset.univ o (zeroAnchor o f)) := by
  intro z t
  induction f using MvPolynomial.induction_on with
  | C c => simp [zeroAnchor, uncenter_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, hf]
    by_cases hi : i = o
    · simp [zeroAnchor, hi]
    · simp [zeroAnchor, hi, uncenter_X, sub_sub_sub_cancel_right]

theorem invariant_of_raising {n : ℕ} {f : P n}
    (h : (∑ i, chargedPartial i f) = 0) : TranslationInvariant f := by
  have hh : globalRaise f = 0 := by
    simpa only [globalRaise, clusterRaise, vectorField, pow_zero, one_mul] using h
  have he := anchor_invariant 0 f
  rw [← global_center_zeroAnchor 0 f hh, center_inverse] at he
  exact he

end FQHEResearch.JainA05RankStability
