import FQHEResearch.PairedH04Seven
import FQHEResearch.PairedH04Four

open scoped BigOperators
namespace FQHEResearch.PairedH04
open MvPolynomial
open FQHEResearch.PairedH01
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA01OriginalLocalBinding
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainActualPartial

open FQHEResearch.JainA01PhysicalSpectatorRows
open FQHEResearch.JainRDInternalCoordinates

variable {k p : ℕ} (s : Seven k p)

/-- Each of the four coefficients has the stated seven-electron
degree. The seventh exponent 6p+2 contributes eight after stripping
the six crossing factors of power p-1. -/
theorem seven_degree (hp : 0 < p) (a b : Bool) :
    let d := label k p s.m a b
    let i := particleEquiv (k+3) (seventh (by have := s.hk; omega : 4 ≤ k+3)).val
    i ∉ Set.range (site k) ∧ d i = 6*(p-1)+8 ∧
    (∑ j : Fin 6, d (site k j)) + d i = 21*(p-1)+26 := by
  dsimp only
  constructor
  · rintro ⟨j,hj⟩
    have he := (particleEquiv (k+3)).injective hj
    have h := (insideFrame (by omega : 3 ≤ k+3) j).prop
    rw [he,(seventh _).prop] at h
    contradiction
  · simp only [label_at, fullLabel_outside, s.next, label_site, label16_degree p hp,sixCut]
    omega

/-- R and D on each internal pair in genuine seven-electron
Taylor coordinates, with no flux or size dependence in the weights. -/
noncomputable def sevenPrefix (a b : Bool) : Module.Dual ℂ (P (N k)) :=
  ((localRD p a false*localRD p b false:ℝ):ℂ) • coefficient (label k p s.m false false) +
  ((localRD p a false*localRD p b true:ℝ):ℂ) • coefficient (label k p s.m false true) +
  ((localRD p a true*localRD p b false:ℝ):ℂ) • coefficient (label k p s.m true false) +
  ((localRD p a true*localRD p b true:ℝ):ℂ) • coefficient (label k p s.m true true)

/-- The row 12a + (t+1)c from (K.7), without the critical prefactor. -/
noncomputable def sevenTest (t : ℂ) : Module.Dual ℂ (P (N k)) :=
  (12:ℂ) • (sevenPrefix s false true - (1/4:ℂ) • sevenPrefix s true false) +
    (t+1) • sevenPrefix s true true

theorem seven_prefix_eq (hp : 0 < p) (a b : Bool) (w : W k p) :
    sevenPrefix s a b (particleComplexEquiv (k+2) w.val) = prefixCoeff k p s.m a b w := by
  let f := toFlux k p hp w
  have he (u v : Bool) : coefficient (label k p s.m u v)
      (particleComplexEquiv (k+2) w.val) = coeffW k p s.m u v w :=
    (coeffW_transport k p w f rfl s.m u v).symm
  simp only [sevenPrefix,prefixCoeff,LinearMap.add_apply,LinearMap.smul_apply,he]

theorem seven_test_eq (hp : 0 < p) (t : ℂ) (w : W k p) :
    sevenTest s t (particleComplexEquiv (k+2) w.val) = sevenRow s t w := by
  obtain ⟨_,ha,hb,hc⟩ := prefix_coordinates k p hp s.m w
  simp only [sevenTest,sevenRow,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,seven_prefix_eq s hp,ha,hb,hc]
  ring

end FQHEResearch.PairedH04
