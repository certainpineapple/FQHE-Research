import FQHEResearch.LaughlinE05Coefficients
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

variable {a : ℕ}

def cThree (n s : ℕ) : ℝ :=
  (((n : ℝ)+2)-(s : ℝ)) * (((n : ℝ)+1)-(s : ℝ)) / 2

theorem cThree_le {n s : ℕ} (hs : s ≤ n) :
    cThree n s = (((2+(n-s)).choose 2 : ℕ) : ℝ) := by
  rw [Nat.cast_choose_two]
  unfold cThree
  push_cast
  rw [Nat.cast_sub hs]
  ring

theorem cThree_missing {n s : ℕ} (hs : s ≤ 2) (hn : ¬ s ≤ n) : cThree n s = 0 := by
  interval_cases s <;> interval_cases n <;> norm_num [cThree] at *

theorem shift_coeff (d s : Expo a) (hs : ∀ i, s i ≤ 2) (k : ℕ) :
    coeff d (monomial s 1 * g a 3 k) =
      if (∑ i, d i) = k + ∑ i, s i then ∏ i, cThree (d i) (s i) else 0 := by
  rw [coeff_monomial_mul']
  by_cases h : s ≤ d
  · rw [if_pos h,one_mul,coeff_three]
    have he : (∑ i, (d-s) i) + ∑ i, s i = ∑ i, d i := by
      rw [← sum_add_distrib]
      congr 1
      funext i
      exact Nat.sub_add_cancel (h i)
    by_cases hk : (∑ i, d i) = k + ∑ i, s i
    · rw [if_pos hk,if_pos (by omega : (∑ i, (d-s) i) = k)]
      apply prod_congr rfl
      intro i _
      exact (cThree_le (h i)).symm
    · rw [if_neg hk,if_neg (by omega : (∑ i, (d-s) i) ≠ k)]
  · rw [if_neg h]
    by_cases hk : (∑ i, d i) = k + ∑ i, s i
    · rw [if_pos hk]
      obtain ⟨i,hi⟩ : ∃ i, ¬ s i ≤ d i := by simpa only [Finsupp.le_def,not_forall] using h
      symm
      exact prod_eq_zero (mem_univ i) (cThree_missing (hs i) hi)
    · rw [if_neg hk]

end
end FQHEResearch.LaughlinE05
