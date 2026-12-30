import FQHEResearch.StaticD03SpinorTaylor
import FQHEResearch.StaticD03FiniteJet

/-! Transport coefficients without the fixed-degree restriction. In
a moving chart the binomial order can exceed the number of common
factors. The corresponding falling factorial contains an exact zero. -/

namespace FQHEResearch.StaticD03.Chart
open Polynomial
noncomputable section

theorem even_full (m k : ℕ) (t : ℝ) (P : Polynomial ℝ) :
    (((1 + C t * X^2)^m) * P).coeff k =
    ∑ j ∈ Finset.range (k/2+1), (m.choose j : ℝ) * t^j * P.coeff (k-2*j) := by
  by_cases hm : k/2 ≤ m
  · exact even_product m k t P hm
  rw [add_comm, add_pow, Finset.sum_mul, finset_sum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← map_pow, ← Polynomial.C_eq_natCast, ← pow_mul]
  refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset
    (Finset.range_mono (show m+1 ≤ k/2+1 by omega)) ?_)
  · intro j hj
    have := Finset.mem_range.mp hj
    rw [mul_assoc, mul_comm (C _ * _), mul_assoc, coeff_C_mul, mul_comm P, mul_assoc,
      coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), mul_assoc]
  · intro j _ hj
    have ht : m < j := by simpa [Finset.mem_range] using hj
    rw [Nat.choose_eq_zero_of_lt ht, Nat.cast_zero, zero_mul, zero_mul]

theorem common_full {m j N : ℕ} (hn : 0 < N) (hm : m ≤ N+1) :
    common m j (1/N) = (N+1-m).choose j * (-(1/(N:ℝ))^2)^j := by
  by_cases hb : m+j ≤ N+1
  · exact common_flux hn hb
  have ht : N+1-m < j := by omega
  have hf : falling 1 1 m j (1/N) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr ht) ?_
    rw [Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [common, hf, Nat.choose_eq_zero_of_lt ht, Nat.cast_zero, zero_mul, mul_zero, zero_div]

theorem carrier_full {N a c k : ℕ} (hn : 0 < N) (hk : max a c ≤ N+1) (t : ℝ) :
    ((1 + C t * X)^(N+1-a) * (1 - C t * X)^(N+1-c)).coeff k =
      t^k * signs (N+1-c) (N+1-a) k ∧
    signs (N+1-c) (N+1-a) k * (1/(N:ℝ))^k = carrier a c k (1/N) := by
  constructor
  · rw [mul_comm, signs_coeff]
  rw [mul_comm, ← signs_coeff, mul_comm, frame_product hk, even_full, carrier]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [signs_coeff, common_full hn hk]

theorem common_chart {N a c k : ℕ} (hn : 0 < N) (hk : max a c ≤ N+1) (w : ℝ) :
    ((1 + C (w/N) * X)^(N+1-a) * (1 - C (w/N) * X)^(N+1-c)).coeff k =
      carrier a c k (1/N) * w^k := by
  obtain ⟨h₁,h₂⟩ := carrier_full (k := k) hn hk (w/N)
  rw [h₁, ← h₂, div_pow, div_pow, one_pow]
  ring

end
end FQHEResearch.StaticD03.Chart