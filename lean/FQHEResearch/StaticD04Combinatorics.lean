import FQHEResearch.StaticD03Binomial
import FQHEResearch.StaticD07Envelope

/-! Finite identities for the two-mode estimates, including the
vanishing coefficients when an occupation is exceeded. -/

namespace FQHEResearch.StaticD04
open StaticD07 Polynomial
noncomputable section

theorem vandermonde (m n r : ℕ) :
    (∑ j ∈ Finset.range (r+1), (m.choose j:ℝ) * n.choose (r-j)) = (m+n).choose r := by
  have he (a k : ℕ) : ((1+X:Polynomial ℝ)^a).coeff k = a.choose k := by
    simpa using StaticD03.Chart.power_coeff a k 1
  rw [← he, pow_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [he]

theorem exchange (m n j : ℕ) :
    (m.choose j:ℝ) * n.descFactorial j = (n.choose j:ℝ) * m.descFactorial j := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

theorem falling_pair {j n : ℕ} (hj : j ≤ n) (m : ℕ) :
    (n.descFactorial j : ℝ) * m.descFactorial (n-j) =
    n.factorial * (m.choose (n-j) : ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose m, Nat.cast_mul,
    mul_left_comm,← mul_assoc,← Nat.cast_mul,Nat.factorial_mul_descFactorial hj]

theorem crossing_identity {n r j : ℕ} (hr : j ≤ r) (hn : j ≤ n) (d t : ℕ) :
    ((r.choose j:ℝ) * n.descFactorial j)^2 * d.descFactorial (n-j) * t.descFactorial (r-j) =
    ((n.choose j:ℝ) * t.choose (r-j)) * ((r.choose j:ℝ) * d.choose (n-j)) *
      (r.factorial:ℝ) * (n.factorial:ℝ) := by
  rw [sq]
  conv_lhs => lhs; lhs; rhs; rw [exchange]
  rw [show ((r.choose j:ℝ) * n.descFactorial j) * ((n.choose j:ℝ) * r.descFactorial j) *
      d.descFactorial (n-j) * t.descFactorial (r-j) =
      (r.choose j:ℝ) * n.choose j *
        ((n.descFactorial j:ℝ) * d.descFactorial (n-j)) *
        ((r.descFactorial j:ℝ) * t.descFactorial (r-j)) by ring,
    falling_pair hn,falling_pair hr]
  ring

theorem split_sum {n t r : ℕ} (hr : r ≤ n) :
    (∑ j ∈ Finset.range (r+1), (r.choose j:ℝ) * (n+t-r).choose (n-j)) = (n+t).choose t := by
  have ht : r+(n+t-r) = n+t := by omega
  have hs := vandermonde r (n+t-r) n
  rw [ht] at hs
  rw [← Nat.choose_symm (Nat.le_add_left t n), Nat.add_sub_cancel]
  refine Eq.trans ?_ hs
  exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) (fun j _ hj => by
    have h : r < j := by simpa using hj
    simp [Nat.choose_eq_zero_of_lt h])

end
end FQHEResearch.StaticD04
