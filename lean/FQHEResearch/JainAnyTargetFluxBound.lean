import FQHEResearch.JainAnyTargetActual

namespace FQHEResearch.JainAnyTargetFluxBound
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainActualQuotientExtrema
open FQHEResearch.JainActualResidualSupport
open FQHEResearch.JainActualProjectedExtrema
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainParticleMaxGrade
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainElectronicGlobalChain

theorem coeff_common_shift {n : ℕ} (P : Poly n) (m : Fin n×Bool→ℕ) :
    MvPolynomial.coeff (exponentVector m) P=
      MvPolynomial.coeff (exponentVector (fun i=>m i+1)) (particleMonomial n*P) := by
  unfold particleMonomial
  have he : exponentVector (fun i=>m i+1)=
      exponentVector (fun _ : Fin n×Bool=>1)+exponentVector m := by
    ext i
    change m i+1=1+m i
    omega
  rw [he,MvPolynomial.coeff_monomial_mul]
  simp

/-- Actual arbitrary-target p ordinary projected polynomial
does not exceed the target flux M_p. Reuses true residual
coordinate maximum and actual individual Vandermonde maximum. -/
theorem target_shifted_max (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q0 : Poly (k+3))
    (hQ0 : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q0)
    (c : Fin (k+3)×Bool) :
    degreeBound (coordinateDegree c) true
      (p*(2*(k+3)-1)+(k+3)-1)
      (particleMonomial (k+3)*((orderedVandermonde (k+3))^(p-1)*Q0)) := by
  let n := k+3
  let Q := particleMonomial n*Q0
  have hdiv : shiftedProjectedPolynomial n q (physicalM n q)=
      (orderedVandermonde n)^(q-1)*Q := by
    rw [shifted_eq_particleMonomial_mul,hQ0]
    unfold Q n
    ring
  have hQ : Q≠0 := by
    intro hz
    exact native_polynomial_ne_zero k q hq (by rw [hdiv,hz,mul_zero])
  have hQmax := actual_residual_coordinate_max n q (by omega) hq Q hQ hdiv c
  have hV := (orderedVander_coordinate_max n (p-1) c).1
  have hh := degreeBound_mul (coordinateDegree c) (coordinateDegree_add c) true _
    _ ((orderedVandermonde n)^(p-1)) Q hV hQmax
  have he : (p-1)*(2*n-1)+(3*n-2)=p*(2*n-1)+n-1 := by
    have hp1 : p=p-1+1 := by omega
    have hp2 : p*(2*n-1)=(p-1)*(2*n-1)+(2*n-1) := by
      calc
        _=(p-1+1)*(2*n-1) := by rw [← hp1]
        _=_ := by ring
    rw [hp2]
    omega
  rw [he] at hh
  have hEq : particleMonomial n*((orderedVandermonde n)^(p-1)*Q0)=
      (orderedVandermonde n)^(p-1)*Q := by unfold Q; ring
  rw [hEq]
  exact hh

theorem target_outside_zero (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q0 : Poly (k+3))
    (hQ0 : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q0)
    (m : Fin (k+3)×Bool→ℕ) (c : Fin (k+3)×Bool)
    (h : p*(2*(k+3)-1)+(k+3)-2<m c) :
    MvPolynomial.coeff (exponentVector m) ((orderedVandermonde (k+3))^(p-1)*Q0)=0 := by
  by_contra hd
  rw [coeff_common_shift] at hd
  have hm := target_shifted_max k p q hp hq Q0 hQ0 c _ hd
  change m c+1≤p*(2*(k+3)-1)+(k+3)-1 at hm
  omega

end FQHEResearch.JainAnyTargetFluxBound
