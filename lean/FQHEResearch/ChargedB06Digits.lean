import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! Radix arithmetic for exact reduction of translation matrices. -/

namespace FQHEResearch.ChargedB06

def base := 2 ^ 48
def digit (v i : ℕ) := v / base ^ i % base

theorem base_pos : 0 < base := by decide

theorem digit_zero (v : ℕ) : digit v 0 = v % base := by simp [digit]

theorem digit_succ (v i : ℕ) : digit v (i+1) = digit (v/base) i := by
  rw [digit, digit, Nat.div_div_eq_div_mul, pow_succ']

theorem digit_add {a b : ℕ} (h : ∀ i, digit a i + digit b i < base)
    (i : ℕ) : digit (a+b) i = digit a i + digit b i := by
  induction i generalizing a b with
  | zero =>
    have h0 := h 0
    simp only [digit_zero] at *
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0
    rw [digit_zero, digit_zero] at h0
    have he : (a+b)/base = a/base + b/base := by
      apply ((Nat.div_mod_unique (a := a+b) (c := a%base + b%base) base_pos).mpr
        ⟨?_, h0⟩).1
      rw [Nat.mul_add, Nat.add_add_add_comm, Nat.mod_add_div, Nat.mod_add_div]
    rw [digit_succ, he, digit_succ, digit_succ]
    exact ih (fun j => by simpa only [digit_succ] using h (j+1))

theorem digit_scale {a c : ℕ} (h : ∀ i, c * digit a i < base)
    (i : ℕ) : digit (c*a) i = c * digit a i := by
  induction i generalizing a with
  | zero =>
    have h0 := h 0
    simp only [digit_zero] at *
    exact ((Nat.div_mod_unique (a := c*a) (d := c*(a/base)) base_pos).mpr
      ⟨by rw [mul_left_comm base c, ← Nat.mul_add, Nat.mod_add_div], h0⟩).2
  | succ i ih =>
    have h0 := h 0
    rw [digit_zero] at h0
    have he : (c*a)/base = c*(a/base) :=
      ((Nat.div_mod_unique (a := c*a) base_pos).mpr
        ⟨by rw [mul_left_comm base c, ← Nat.mul_add, Nat.mod_add_div], h0⟩).1
    rw [digit_succ, he, digit_succ]
    exact ih (fun j => by simpa only [digit_succ] using h (j+1))

def unitWord (i : ℕ) := 1 <<< (48*i)

theorem unitWord_eq (i : ℕ) : unitWord i = base^i := by
  rw [unitWord, Nat.shiftLeft_eq, one_mul, pow_mul, base]

theorem digit_unit (i j : ℕ) : digit (unitWord i) j = if i = j then 1 else 0 := by
  rw [unitWord_eq, digit]
  rcases Nat.lt_trichotomy i j with h | h | h
  · have hl : base^i < base^j := Nat.pow_lt_pow_right (by decide) h
    rw [Nat.div_eq_of_lt hl, Nat.zero_mod, if_neg h.ne]
  · subst i
    rw [Nat.div_self (Nat.pow_pos base_pos), if_pos rfl, Nat.mod_eq_of_lt (by decide)]
  · rw [Nat.pow_div h.le base_pos, if_neg h.ne']
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show i-j ≠ 0 by omega)
    rw [ht, pow_succ, Nat.mul_mod_left]

end FQHEResearch.ChargedB06
