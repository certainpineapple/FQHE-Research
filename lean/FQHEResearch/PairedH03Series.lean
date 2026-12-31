import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-! Finite and stable partition generating functions, coefficient by coefficient. -/
noncomputable section
namespace FQHEResearch.PairedH03
open PowerSeries Finset

abbrev Series := PowerSeries ℕ

def multiples (k : ℕ) : Series := mk fun i => if i % k = 0 then 1 else 0

theorem multiples_step (k : ℕ) : multiples k.succ = 1 + X^k.succ * multiples k.succ := by
  ext i
  rw [map_add, coeff_one, coeff_X_pow_mul']
  simp only [multiples, coeff_mk]
  by_cases hi : k.succ ≤ i
  · rw [if_pos hi, if_neg (by omega : i ≠ 0), zero_add, Nat.mod_eq_sub_mod hi]
  · rw [if_neg hi, Nat.mod_eq_of_lt (by omega : i < k.succ), add_zero]

def parts : ℕ → Series
  | 0 => 1
  | k+1 => parts k * multiples (k+1)

theorem parts_step (k : ℕ) : parts (k+1) = parts k + X^(k+1) * parts (k+1) := by
  conv_lhs => rw [parts, multiples_step]
  conv_rhs => rw [parts]
  simp only [Nat.succ_eq_add_one]
  ring

theorem parts_stable {i k : ℕ} (h : i ≤ k) : coeff ℕ i (parts k) = coeff ℕ i (parts i) := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [parts_step, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero, ih]

def unrestricted : Series := mk fun i => coeff ℕ i (parts i)

theorem parts_eq {i k : ℕ} (h : i ≤ k) : coeff ℕ i (parts k) = coeff ℕ i unrestricted := by
  rw [unrestricted, coeff_mk, parts_stable h]

theorem parts_mul_eq (q : Series) {i k : ℕ} (h : i ≤ k) :
    coeff ℕ i (parts k * q) = coeff ℕ i (unrestricted * q) := by
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  have he := mem_antidiagonal.mp hp
  rw [parts_eq (show p.1 ≤ k by omega)]

theorem parts_two_eq {i k l : ℕ} (h : i ≤ k) (g : i ≤ l) :
    coeff ℕ i (parts k * parts l) = coeff ℕ i (unrestricted^2) := by
  rw [parts_mul_eq _ h, mul_comm, parts_mul_eq _ g, pow_two]

def rectangle (d r : ℕ) : Series := X^(r*(r+d)) * parts r * parts (r+d)

def boundary (d r : ℕ) : Series := X^((r+1)*(r+d+1)) * parts r * parts (r+d+1)

theorem rectangle_zero (d : ℕ) : rectangle d 0 + boundary d 0 = rectangle (d+1) 0 := by
  simp only [rectangle, boundary, zero_mul, zero_add, pow_zero, one_mul, mul_one, show parts 0 = 1 from rfl]
  exact (parts_step d).symm

theorem rectangle_step (d r : ℕ) :
    rectangle d (r+1) + boundary d (r+1) = rectangle (d+1) (r+1) + boundary d r := by
  unfold rectangle boundary
  rw [show r+1+d = r+d+1 by omega, show r+1+(d+1) = r+d+1+1 by omega]
  conv_lhs => lhs; lhs; rhs; rw [parts_step]
  conv_rhs => lhs; rhs; rw [parts_step (r+d+1)]
  rw [show (r+1)*(r+d+1+1) = (r+1)*(r+d+1)+(r+1) by ring,
    show (r+1+1)*(r+d+1+1) = (r+1)*(r+d+1)+(r+1)+(r+d+1+1) by ring]
  simp only [pow_add]
  ring

theorem rectangle_sum (d n : ℕ) :
    (∑ r ∈ range (n+1), rectangle d r) + boundary d n =
      ∑ r ∈ range (n+1), rectangle (d+1) r := by
  induction n with
  | zero => simpa using rectangle_zero d
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun r => rectangle (d+1) r), add_assoc,
      rectangle_step, add_comm (rectangle (d+1) _), ← add_assoc, ih]

end FQHEResearch.PairedH03
