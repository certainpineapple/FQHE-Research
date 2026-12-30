import FQHEResearch.LaughlinE05Shift
import Mathlib.Algebra.BigOperators.Intervals

namespace FQHEResearch.LaughlinE05
open PowerSeries Finset
noncomputable section

variable {R : Type} [CommRing R]

theorem coeff_one_sub_pow (r j : ℕ) :
    coeff R j ((1-X)^r) = (-1 : R)^j * (r.choose j : R) := by
  rw [sub_eq_add_neg, add_comm, add_pow, map_sum]
  have term (d : ℕ) :
      (-X : PowerSeries R)^d * (1 : PowerSeries R)^(r-d) * (r.choose d : PowerSeries R) =
       C R ((-1:R)^d * ↑(r.choose d)) * X^d := by
    rw [neg_pow,one_pow,mul_one,map_mul,map_pow,map_neg,map_one,map_natCast]
    ring
  simp only [term,coeff_C_mul_X_pow]
  by_cases h : j ≤ r
  · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp
    · intro d _ hd
      simp [hd.symm,hd]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    refine sum_eq_zero fun d hd => ?_
    have hne : j ≠ d := by have := mem_range.mp hd; omega
    simp [hne,hne.symm]

theorem shifted_product (H : PowerSeries R) (v : ℕ → R) (r i n : ℕ) :
    coeff R n (H * shifted ((1-X)^r) v i) =
      ∑ d ∈ range (r+1), if d ≤ n then
        (-1 : R)^d * (r.choose d : R) * coeff R (n-d) H * v (i+d) else 0 := by
  rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [shifted,coeff_mk,coeff_one_sub_pow]
  rw [← sum_filter]
  have he : (range (r+1)).filter (· ≤ n) = (range n.succ).filter (· ≤ r) := by
    ext d
    simp only [mem_filter, mem_range]
    omega
  rw [he, sum_filter]
  apply sum_congr rfl
  intro d _
  split
  · ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem finite_relation (H : PowerSeries R) (g : ℕ → R) (r L i p : ℕ) :
    (-1 : R)^r * exterior (fun j => coeff R j H) g r r (L+i+r) p =
      coeff R (p+1) (H * shifted ((1-X)^r) (fun j => g (L+j)) i) := by
  rw [shifted_product, exterior, ← sum_range_reflect, mul_sum]
  apply sum_congr rfl
  intro d hd
  have h : d ≤ r := by have := mem_range.mp hd; omega
  rw [Nat.add_sub_cancel]
  by_cases he : d ≤ p+1
  · rw [if_pos he, if_pos ⟨by omega,by omega⟩, Nat.choose_symm h,
      show L+i+r-(r-d) = L+(i+d) by omega, show p+(r-d)+1-r = p+1-d by omega]
    have hn : (-1 : R)^r * (-1 : R)^(r-d) = (-1 : R)^d := by
      rw [← pow_add, show r+(r-d) = 2*(r-d)+d by omega, pow_add, pow_mul]
      simp
    simp only [← mul_assoc,hn]
  · rw [if_neg he, if_neg (by omega),mul_zero]

/-- Vanishing of the exterior relations determines H on the whole
sequence of generator classes by formal inversion. -/
theorem top_acts (H E : PowerSeries R) (g : ℕ → R) (r L : ℕ)
    (he : E * H = 1) (h0 : coeff R 0 H = 1)
    (hf : ∀ k p, L+r ≤ k → exterior (fun j => coeff R j H) g r r k p = 0) :
    Acts H ((mk 1)^r) (fun j => g (L+j)) := by
  apply acts_inverse he
  intro i
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply] at h0
    simp [shifted, coeff_zero_eq_constantCoeff_apply,h0]
  | succ p =>
    rw [← finite_relation, hf _ _ (by omega),mul_zero,coeff_succ_C]

end
end FQHEResearch.LaughlinE05
