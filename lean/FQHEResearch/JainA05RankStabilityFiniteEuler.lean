import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! Paper I, §11. Finite Euler recurrence for the cross factor.
Iterating the recurrence gives ordered compositions with positive
integer denominators. This keeps the terms separate instead of
grouping them by partitions. No formal logarithm is needed. -/

open Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior

variable {R I : Type*} [CommRing R]

private theorem geometric (b : R) (P Q : R[X]) (he : P = (1-C b*X)*Q) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), b^(k+1) * P.coeff (n-k) = b * Q.coeff n := by
  induction n with
  | zero => simp [he, sub_mul, mul_assoc]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hs : (∑ k ∈ Finset.range (n+1), b^(k+1+1) * P.coeff (n+1-(k+1))) =
        b * (b * Q.coeff n) := by
      rw [← ih, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_add_right,pow_succ']; ring
    rw [hs, he, sub_mul, one_mul, mul_assoc, Nat.sub_zero, coeff_sub, coeff_C_mul, coeff_X_mul]
    ring

variable [Fintype I]

noncomputable def unitCross (B : I → R) (p : ℕ) : R[X] := (∏ i, (1-C (B i)*X))^p

theorem unitCross_zero (B : I → R) (p : ℕ) : (unitCross B p).coeff 0 = 1 := by
  rw [← Polynomial.constantCoeff_apply, unitCross, map_pow, map_prod]
  simp

private theorem derivative_product [DecidableEq I] (f : I → R[X]) :
    derivative (∏ i, f i) =
      ∑ i, (∏ j ∈ Finset.univ.erase i, f j) * derivative (f i) :=
  Polynomial.derivative_prod (f:=f) (s:=Finset.univ.val)

theorem unitCross_rec (B : I → R) (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    ((n:R)+1) * (unitCross B p).coeff (n+1) =
      -(p:R) * ∑ k ∈ Finset.range (n+1),
        (∑ i, B i^(k+1)) * (unitCross B p).coeff (n-k) := by
  classical
  let f (i) : R[X] := 1-C (B i)*X
  let F := ∏ i, f i
  let Q (i) := (∏ j ∈ Finset.univ.erase i, f j) * F^(p-1)
  have hm (i) : unitCross B p = (1-C (B i)*X) * Q i := by
    change F^p = f i * ((∏ j ∈ Finset.univ.erase i, f j) * F^(p-1))
    rw [← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (pow_sub_mul_pow F hp).symm.trans (by simp [F,mul_comm])
  have hd : derivative (unitCross B p) = C (-(p:R)) * ∑ i, C (B i) * Q i := by
    change derivative ((∏ i, f i)^p) = _
    rw [derivative_pow, derivative_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : derivative (f i) = -C (B i) := by simp [f,derivative_mul]
    rw [hf, map_neg]
    unfold Q F
    ring
  rw [mul_comm, ← coeff_derivative, hd, coeff_C_mul, finset_sum_coeff]
  simp only [coeff_C_mul, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact congrArg (-(p:R) * ·) (Finset.sum_congr rfl fun i _ => (geometric _ _ _ (hm i) n).symm)

end FQHEResearch.JainA05RankStability.Exterior
