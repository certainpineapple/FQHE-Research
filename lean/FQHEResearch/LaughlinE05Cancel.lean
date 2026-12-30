import FQHEResearch.LaughlinE05Witness
import FQHEResearch.LaughlinE05Truncation

namespace FQHEResearch.LaughlinE05
open PowerSeries Finset
noncomputable section

variable {K : Type} [Field K] {r : ℕ}

theorem ones_elem (K : Type) [Field K] (r i : ℕ) :
    ones K r (elem K r i) = coeff K i ((1-X)^r) := by
  rw [coeff_one_sub_pow,elem]
  split
  · subst i; simp
  split
  · simp [ones]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem reduced_sum_full (hr : 2 ≤ r) :
    (∑ i ∈ range (r+1), coeff K i (reduced r ((1-X)^r))) = 0 := by
  cases r with
  | zero => omega
  | succ b =>
    rw [sum_range_succ,reduced_sum (R := K) (by omega : 0 < b),
      reduced_coeff,sub_self,zero_mul,add_zero]

theorem sum_binomial (hr : 0 < r) :
    (∑ i ∈ range (r+1), coeff K i ((1-X)^r)) = 0 := by
  have he := add_pow (-1 : K) 1 r
  simp only [neg_add_cancel,zero_pow hr.ne',one_pow,mul_one] at he
  simp only [coeff_one_sub_pow,← he]

theorem cancel (K : Type) [Field K] (k : ℕ) (hr : 2 ≤ r) :
    ∑ i ∈ range (r+1), ones K r (factor K r r k i) = 0 := by
  calc
    _ = ((k : K) + ((r-1:ℕ):K)*r) *
            (∑ i ∈ range (r+1), coeff K i ((1-X)^r)) -
          ((r-1:ℕ):K) * ∑ i ∈ range (r+1), coeff K i (reduced r ((1-X)^r)) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [factor,map_mul,map_natCast,ones_elem,reduced_coeff,Nat.cast_add,Nat.cast_mul]
      ring
    _ = 0 := by rw [sum_binomial (by omega),reduced_sum_full hr,mul_zero,mul_zero,sub_zero]

end
end FQHEResearch.LaughlinE05
