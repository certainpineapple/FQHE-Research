import FQHEResearch.StaticD03Carrier
import Mathlib.Algebra.Polynomial.Coeff

/-! Coefficient identities for the two common spinor factors. -/

namespace FQHEResearch.StaticD03.Chart
open Polynomial
noncomputable section

theorem power_coeff (a k : ℕ) (t : ℝ) :
    ((1 + C t * X)^a).coeff k = (a.choose k : ℝ) * t^k := by
  rw [add_comm, add_pow, finset_sum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← map_pow, ← Polynomial.C_eq_natCast,
    coeff_mul_C, coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ a
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
    · simp [mul_comm]
    · intro i _ hi
      simp [hi, Ne.symm hi]
  · rw [Nat.choose_eq_zero_of_lt (by omega : a < k), Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hn : i ≠ k := by have := Finset.mem_range.mp hi; omega
    simp [hn, Ne.symm hn]

theorem signs_coeff (a c k : ℕ) (t : ℝ) :
    (((1 - C t * X)^a) * ((1 + C t * X)^c)).coeff k = t^k * signs a c k := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, signs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he : t^k = t^j * t^(k-j) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [power_coeff, power_coeff, neg_pow, he]
  ring

theorem even_product (m k : ℕ) (t : ℝ) (P : Polynomial ℝ) (hk : k/2 ≤ m) :
    (((1 + C t * X^2)^m) * P).coeff k =
    ∑ j ∈ Finset.range (k/2+1), (m.choose j : ℝ) * t^j * P.coeff (k-2*j) := by
  rw [add_comm, add_pow, Finset.sum_mul, finset_sum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← map_pow, ← Polynomial.C_eq_natCast, ← pow_mul]
  symm
  refine Finset.sum_congr rfl ?_ |>.trans
    (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk)) ?_)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [mul_assoc, mul_comm (C _ * _), mul_assoc, coeff_C_mul, mul_assoc,
      coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
  · intro i _ hi
    have hi' : ¬ i < k/2+1 := by simpa using hi
    rw [mul_assoc, mul_comm (C _ * _), mul_assoc, coeff_C_mul, mul_comm P, mul_assoc,
      coeff_C_mul, coeff_X_pow_mul', if_neg (by omega)]
    ring

end
end FQHEResearch.StaticD03.Chart