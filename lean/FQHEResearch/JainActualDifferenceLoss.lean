import FQHEResearch.JainActualDifferentialProjection
import FQHEResearch.JainVanderDifferenceDvd
import FQHEResearch.JainPrimePowersProduct
import FQHEResearch.JainRealQuotientDescent
import FQHEResearch.FiniteMvPolynomialDomain

open scoped BigOperators
namespace FQHEResearch.JainActualDifferenceLoss
open FQHEResearch.JainActualDifferentialProjection
open FQHEResearch.JainVanderDifferenceDvd
open FQHEResearch.JainPrimePowersProduct
open FQHEResearch.JainRealQuotientDescent
open FQHEResearch.JainAllRowSweep
open FQHEResearch.JainActualPartial
open FQHEResearch.JainVandermondeExpansion
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainProjectedCoefficient

theorem pairPoly_noZeroDivisors (R : Type*) [CommRing R] [NoZeroDivisors R] [Nontrivial R] (n : ℕ) :
    NoZeroDivisors (MvPolynomial (Fin n × Bool) R) := by
  letI : NoZeroDivisors (MvPolynomial (Fin (2*n)) R) := FQHEResearch.finiteMvPolynomial_noZeroDivisors R (2*n)
  let E := MvPolynomial.renameEquiv R (FQHEResearch.JainOrderedParticle.particleEquiv n)
  constructor
  intro P Q h
  have hh := congrArg E h
  simp only [map_mul,map_zero] at hh
  rcases mul_eq_zero.mp hh with hp|hq
  · left
    apply E.injective
    simpa using hp
  · right
    apply E.injective
    simpa using hq

/-- Actual physical differential Slater projection: every term
loses at most two powers of the chosen difference. Signed
summation preserves this actual polynomial divisibility. -/
theorem differentialProjection_loss_two (t q : ℕ) (M : ℝ)
    (a b : Fin (t+1) × Bool) (hne : a≠b) :
    pairDiff (R:=ℂ) a b^(q-2)∣differentialProjection t q M := by
  classical
  unfold differentialProjection
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have hp := pairDiff_pow_dvd_ordered_pow (R:=ℂ) a b hne q
  exact rowSweep_difference_loss_two (partialAt t) (partial_laws t)
    (M : ℂ) (physicalRowData σ) (fullList (t+1)) (fullList_nodup (t+1))
    a b hne q _ hp

/-- Actual ordinary projected polynomial has difference^(q−2):
remove common particle monomial using prime-power cancellation
and descend the genuine complex derivative proof to real coefficients. -/
theorem actual_unshifted_difference_loss_two (t q : ℕ) (M : ℝ)
    (a b : Fin (t+1) × Bool) (hne : a≠b) :
    pairDiff (R:=ℝ) a b^(q-2)∣unshiftedProjectedPolynomial (t+1) q M := by
  letI : NoZeroDivisors (MvPolynomial (Fin (t+1) × Bool) ℂ) :=
    pairPoly_noZeroDivisors ℂ (t+1)
  letI : IsDomain (MvPolynomial (Fin (t+1) × Bool) ℂ) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  have h := differentialProjection_loss_two t q M a b hne
  rw [differentialProjection_eq,shifted_eq_particleMonomial_mul,map_mul] at h
  have hh := prime_power_cancel (pairDiff (R:=ℂ) a b)
    (MvPolynomial.map Complex.ofRealHom (particleMonomial (t+1)))
    (MvPolynomial.map Complex.ofRealHom (unshiftedProjectedPolynomial (t+1) q M))
    (q-2) (pairDiff_prime t a b hne) (pairDiff_not_dvd_shift (t+1) a b) h
  apply real_dvd_of_complex_dvd
  simpa [pairDiff,map_pow,map_sub,MvPolynomial.map_X] using hh

end FQHEResearch.JainActualDifferenceLoss
