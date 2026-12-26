import FQHEResearch.JainA02Eq14Factors
import Mathlib.Algebra.Polynomial.Div

open Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA02FiveResidualCancel
variable {R : Type*} [CommRing R] [IsDomain R]

theorem coeff_mul_zero_actual (A B : R[X]) : (A*B).coeff 0=A.coeff 0*B.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_mul]

/-- Exact minimum shift order of a known factor, followed by
a strictly stronger physical lower degree bound of the product,
forces the residual constant coefficient to vanish. This is
the original Eq14 10→11 cancellation, with no division by a
possibly zero outside factor. -/
theorem residual_constant_zero (F T H : R[X]) (r : ℕ)
    (hF : F=X^r*H) (hH : H.coeff 0≠0)
    (h : X^(r+1)∣F*T) : T.coeff 0=0 := by
  have h0 := X_pow_dvd_iff.mp h r (by omega)
  rw [hF,mul_assoc] at h0
  have h0' : (X^r*(H*T)).coeff (0+r)=0 := by simpa only [zero_add] using h0
  rw [coeff_X_pow_mul,coeff_mul_zero_actual] at h0'
  exact (mul_eq_zero.mp h0').resolve_left hH

/-- Actual product leading order is the sum of its factors'
leading orders, with a nonzero leading coefficient in a domain.
This is used with the complete Eq14 product, including all
spectators. -/
theorem product_min_order {I : Type*} [DecidableEq I] (S : Finset I)
    (F H : I→R[X]) (r : I→ℕ)
    (hF : ∀ i∈S,F i=X^(r i)*H i)
    (hH : ∀ i∈S,(H i).coeff 0≠0) :
    (∏ i∈S,F i)=X^(∑ i∈S,r i)*(∏ i∈S,H i) ∧
      (∏ i∈S,H i).coeff 0≠0 := by
  classical
  constructor
  · rw [Finset.prod_congr rfl hF,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  · have he : (∏ i∈S,H i).coeff 0=∏ i∈S,(H i).coeff 0 := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        rw [Finset.prod_insert hi,Finset.prod_insert hi,coeff_mul_zero_actual,
          ih (fun j hj=>hF j (Finset.mem_insert_of_mem hj)) (fun j hj=>hH j (Finset.mem_insert_of_mem hj))]
    rw [he]
    exact Finset.prod_ne_zero_iff.mpr hH

/-- Exact power adaptation of a leading-order factor. -/
theorem power_min_order (F H : R[X]) (r k : ℕ)
    (hF : F=X^r*H) (hH : H.coeff 0≠0) :
    F^k=X^(r*k)*H^k ∧ (H^k).coeff 0≠0 := by
  constructor
  · rw [hF,mul_pow,pow_mul]
  · have he : (H^k).coeff 0=(H.coeff 0)^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,pow_succ,coeff_mul_zero_actual,ih]
    rw [he]
    exact pow_ne_zero _ hH

end FQHEResearch.JainA02FiveResidualCancel
