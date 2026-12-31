import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-! V.1 and W.1. The disk grade uses a natural number, clipping the
formal value −1 at one particle. Only m ≥ 2 enters the window threshold. -/

namespace FQHEResearch.OrbitalWindow

def base (p m : ℕ) := p * m.choose 2 + m^2 / 4 - m

def target (p k : ℕ) := (p-1) * k.choose 2 + k*(k-3)

def threshold (p k : ℕ) := target p k + 1 - base p (k-1)

variable {p m k : ℕ}

theorem choose_two (m : ℕ) : m.choose 2 * 2 + m = m^2 := by
  rw [Nat.choose_two_right,← Finset.sum_range_id,Finset.sum_range_id_mul_two]
  cases m with
  | zero => rfl
  | succ m => rw [Nat.succ_sub_one]; ring

theorem square_mod_four (m : ℕ) : m^2 = 4*(m^2/4) + m%2 := by
  have h : m^2%4 = m%2 := by
    rw [sq,Nat.mul_mod]
    have he := Nat.mod_mod_of_dvd m (by decide : 2 ∣ 4)
    have hl := Nat.mod_lt m (by decide : 0 < 4)
    interval_cases m%4 <;> omega
  omega

theorem base_add (hp : 1 ≤ p) (hm : 2 ≤ m) :
    base p m + m = p * m.choose 2 + m^2/4 := by
  unfold base
  apply Nat.sub_add_cancel
  have h := Nat.mul_le_mul_right (m.choose 2) hp
  have ht := choose_two m
  have hl : 2*m ≤ m^2 := by nlinarith
  omega

/-- The parity correction in W.1 is (k−1) mod 2 after multiplying by four. -/
theorem target_eq (hp : 1 ≤ p) (hm : 2 ≤ m) :
    4 * (target p (m+1) + 1) + 5 =
    4 * base p m + 4*(p-1)*m + (m+1)^2 + m%2 := by
  have hb := base_add hp hm
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  unfold target
  rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.succ_sub_one]
  have h : (m+1)*(m+1-3) + 3*(m+1) = (m+1)^2 := by
    rw [mul_comm 3,← Nat.mul_add,Nat.sub_add_cancel (by omega),sq]
  rw [Nat.succ_eq_add_one] at hb ⊢
  linear_combination 4 * h - 4 * hb - 2 * choose_two m + square_mod_four m

theorem threshold_eq (hp : 1 ≤ p) (hk : 3 ≤ k) :
    4 * threshold p k + 5 = 4*(p-1)*(k-1) + k^2 + (k-1)%2 := by
  obtain _ | m := k
  · omega
  have he := target_eq hp (m:=m) (by omega)
  have hx : 9 ≤ (m+1)^2 := by nlinarith
  unfold threshold
  rw [Nat.succ_sub_one]
  omega

theorem threshold_bound (hp : 1 ≤ p) (hk : 3 ≤ k) :
    4 * threshold p k ≤ (k + 2*p)^2 := by
  have h := threshold_eq hp hk
  have hle := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.sub_le p 1)) (Nat.sub_le k 1)
  have hmod : (k-1)%2 ≤ 1 := by omega
  nlinarith

end FQHEResearch.OrbitalWindow
