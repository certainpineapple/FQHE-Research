import FQHEResearch.ChargedF03Counts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Paper III, B.32 and B.36. Both ways of counting the first two
layers match the specialization h = 2 of the fixed-hole formula. -/

namespace FQHEResearch.TwoHoles
open ManyHoles

def visible (n : ℕ) := (n+2).choose 2 + 5*n.choose 2 + 3*(n-1).choose 2

def exception (n : ℕ) :=
  match n with
  | 4 => 6
  | 5 => 11
  | 6 => 11
  | 7 => 3
  | _ => 0

def predicted (n : ℕ) := if n = 2 then 11 else visible n + exception n

theorem twice_choose (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
  simpa [Nat.descFactorial,Nat.factorial,mul_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose n 2).symm

theorem split_cf (n : ℕ) :
    (2*n+2).choose 2 = (n+2).choose 2 + n*(n+2) + n.choose 2 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add,mul_add,twice_choose,twice_choose,twice_choose]
  cases n <;> simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one,
    show (2:ℕ) = 1+1 from rfl, ← add_assoc, Nat.zero_sub] <;> ring

theorem visible_twice (n : ℕ) (hn : 3 ≤ n) :
    2 * visible n + 11*n = 9*n^2 + 8 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold visible
  rw [mul_add,mul_add,mul_left_comm 2 5,mul_left_comm 2 3,
    twice_choose,twice_choose,twice_choose]
  rw [show 3+s-1 = 2+s by omega, show 2+s-1 = 1+s by omega,
    show 3+s+2-1 = 3+s+1 by omega]
  ring

theorem visible_closed (n : ℕ) (hn : 3 ≤ n) :
    visible n = (9*n^2 - 11*n + 8)/2 := by
  have h := visible_twice n hn
  have : 11*n ≤ 9*n^2 := by nlinarith
  omega

theorem visible_split (n : ℕ) (hn : 3 ≤ n) :
    visible n = (2*n+2).choose 2 + 2*n*(n-3) + (n-2).choose 2 := by
  have h := visible_twice n hn
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add,mul_add,twice_choose,twice_choose]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3+s-2 = s+1 by omega, Nat.add_sub_cancel,show 3+s-3 = s by omega,
    show 2*(3+s)+2-1 = 2*(3+s)+1 by omega]
  nlinarith

theorem count_two (s : ℕ) : count s 2 = visible (s+3) := by
  rw [visible_split _ (by omega),count,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_one,term_zero]
  simp only [term,cfCount,symCount,N,q]
  rw [show 2*s+2+3+1+2 = 2*(s+3)+2 by omega, show s+2-1 = s+3-2 by omega]
  simp [mul_comm]

theorem small_counts :
    predicted 2 = 11 ∧ predicted 3 = 28 ∧ predicted 4 = 60 ∧
    predicted 5 = 100 ∧ predicted 6 = 144 ∧ predicted 7 = 189 := by decide

theorem large_count (n : ℕ) (hn : 8 ≤ n) :
    predicted n = (9*n^2 - 11*n + 8)/2 := by
  have he : exception n = 0 := by unfold exception; split <;> omega
  rw [predicted,if_neg (by omega),he,add_zero,visible_closed n (by omega)]

end FQHEResearch.TwoHoles
