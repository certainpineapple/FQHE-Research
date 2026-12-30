import FQHEResearch.LaughlinE05Cancel

namespace FQHEResearch.LaughlinE05
open Finset
noncomputable section

variable {K : Type} [Field K] {r k L : ℕ}

theorem step_sum (p : Coord K) (hr : 2 ≤ r) (hk : r ≤ k) :
    ∑ i ∈ range r, (p * factor K r r k (i+1)) * gen K r r (k-(i+1)) =
      -(k : K) • (p * gen K r r k) := by
  have h := recurrence K (by omega : 0 < r) hk
  rw [sum_range_succ',factor_zero,Nat.sub_zero] at h
  simp only [mul_assoc,← mul_sum,eq_neg_of_add_eq_zero_left h]
  rw [Algebra.smul_def,map_neg,map_natCast]
  ring

theorem cancel_step (b : K) (k : ℕ) (hr : 2 ≤ r) :
    ∑ i ∈ range r, b * ones K r (factor K r r k (i+1)) = -(k : K) * b := by
  have h := cancel K k hr
  rw [sum_range_succ',factor_zero,map_natCast] at h
  rw [← mul_sum,eq_neg_of_add_eq_zero_left h,mul_comm]

variable [CharZero K]

theorem witness_gen (hr : 2 ≤ r) (n : ℤ) (hk : L ≤ k) (p : Coord K) :
    Witness r L n (p * gen K r r k) (ones K r (part (n-k) p)) := by
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases h : k < L+r
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
      exact witness_single p n (by omega : i < r)
    have hi (i : ℕ) (hi : i ∈ range r) :
        Witness r L n ((p * factor K r r k (i+1)) * gen K r r (k-(i+1)))
          (ones K r (part (n-k) p) * ones K r (factor K r r k (i+1))) := by
      have := mem_range.mp hi
      have hh := ih (k-(i+1)) (by omega) (by omega) (p * factor K r r k (i+1))
      rw [part_mul (pure_factor_coeff K r r k (i+1)),map_mul,
        show n-(k-(i+1):ℕ)-(i+1:ℕ)=n-k by omega] at hh
      exact hh
    have hs := Witness.sum (range r) hi
    rw [step_sum p hr (by omega),cancel_step _ k hr] at hs
    have hn : -(k : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hm := hs.smul (-(k:K))⁻¹
    rwa [inv_smul_smul₀ hn,inv_mul_cancel_left₀ hn] at hm

end
end FQHEResearch.LaughlinE05
