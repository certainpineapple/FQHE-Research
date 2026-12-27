import FQHEResearch.JainA10SeparationLeading
import FQHEResearch.JainA10SeparationLift
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The symbol formula of (A.8) in the actual A02 relative ideal.
It holds for all polynomials up to the full spin degree. -/

open MvPolynomial
namespace FQHEResearch.JainA10Separation
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree

variable {q F m d : ℕ} {u : FluxSpace q F}

theorem lift_power_symbol (hu : Channel m u) (hd : d+2*m = (q+1)*F)
    (o : Fin (q+1)) {j : ℕ} (hj : j ≤ d) :
    (lift d u (Polynomial.X^j)).val - X o^j * u.val ∈
      relativeIdeal o Finset.univ (m+1) := by
  have hn : (d.descFactorial j : ℂ) ≠ 0 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) (choose_ne hj)
  have h := Ideal.mul_mem_left _ (C ((d.descFactorial j : ℂ)⁻¹)) (descent_symbol hu hd o hj)
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul] at h
  rw [lift_X, Submodule.coe_smul_of_tower, Algebra.smul_def]
  exact h

theorem lift_symbol (hu : Channel m u) (hd : d+2*m = (q+1)*F) (o : Fin (q+1))
    {g : Polynomial ℂ} (hg : g.natDegree ≤ d) :
    (lift d u g).val - Polynomial.aeval (X o) g * u.val ∈
      relativeIdeal o Finset.univ (m+1) := by
  let I := relativeIdeal o Finset.univ (m+1)
  let π := (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  let A := (FluxSpace q F).subtype.comp (lift d u)
  let B := (LinearMap.mul ℂ (P q) u.val).comp
    (Polynomial.aeval (X o) : Polynomial ℂ →ₐ[ℂ] P q).toLinearMap
  rw [mul_comm (Polynomial.aeval _ _)]
  apply Ideal.Quotient.eq.mp
  refine by_monomials (π.comp A) (π.comp B) ?_ g hg
  intro j hj
  change Ideal.Quotient.mk I (lift d u (Polynomial.X^j)).val =
    Ideal.Quotient.mk I (u.val * Polynomial.aeval (X o) (Polynomial.X^j : Polynomial ℂ))
  conv => rhs; rw [map_pow, Polynomial.aeval_X, mul_comm u.val]
  exact Ideal.Quotient.eq.mpr (lift_power_symbol hu hd o hj)

/-- An input with the specified diagonal factor has precisely this
lift modulo order m+1. This avoids a choice of multiplicity basis. -/
theorem subtract_lift (hu : Channel m u) (hd : d+2*m = (q+1)*F) (o : Fin (q+1))
    {g : Polynomial ℂ} (hg : g.natDegree ≤ d) {b : P q}
    (hb : b - Polynomial.aeval (X o) g ∈ relativeIdeal o Finset.univ 1) :
    u.val*b - (lift d u g).val ∈ relativeIdeal o Finset.univ (m+1) := by
  have hm : u.val * (b - Polynomial.aeval (X o) g) ∈ relativeIdeal o Finset.univ (m+1) := by
    rw [JainA02RelativeOrderExact.relative_order_iff, map_mul]
    apply JainA02RelativeOrderExact.order_mul _ _ _ _ _
    · exact JainA02RelativeOrderExact.relativeIdeal_order _ _ _ (hu.relative o)
    · exact JainA02RelativeOrderExact.relativeIdeal_order _ _ _ hb
  convert Ideal.sub_mem _ hm (lift_symbol hu hd o hg) using 1
  ring

end FQHEResearch.JainA10Separation
