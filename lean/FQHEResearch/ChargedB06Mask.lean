import FQHEResearch.ChargedB06Digits

/-! A bit mask bounds every coefficient at once. -/

namespace FQHEResearch.ChargedB06

def ones (n : ℕ) : ℕ := (unitWord n - 1) / (base - 1)

theorem ones_step (n : ℕ) : ones (n+1) = 1 + base * ones n := by
  have hp : 1 ≤ base := by decide
  have h : (base-1) * ones n + 1 = base^n := by
    have div : base - 1 ∣ base^n-1 := by
      induction n with
      | zero => simp
      | succ k ih =>
        obtain ⟨d,hd⟩ := ih
        refine ⟨1 + base*d, ?_⟩
        have hb := Nat.one_le_pow k base hp
        rw [pow_succ', show base^k = (base-1)*d+1 by omega,
          Nat.mul_add (base-1), mul_one, mul_left_comm (base-1), Nat.mul_add base, mul_one]
        omega
    rw [ones, unitWord_eq, Nat.mul_div_cancel' div, Nat.sub_add_cancel (Nat.one_le_pow n base hp)]
  apply ((Nat.div_mod_unique (a := unitWord (n+1) - 1) (c := 0)
    (show 0 < base-1 by decide)).mpr ?_).1
  refine ⟨?_, by decide⟩
  rw [unitWord_eq, pow_succ', ← h, zero_add, Nat.mul_add (base-1),
    mul_one, mul_left_comm (base-1), Nat.mul_add base, mul_one]
  omega

theorem digit_ones (n i : ℕ) : digit (ones n) i ≤ 1 := by
  induction n generalizing i with
  | zero => simp [ones, unitWord_eq, digit]
  | succ n ih =>
    rw [ones_step]
    cases i with
    | zero => rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide)]
    | succ i =>
      rw [digit_succ, Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt (by decide), zero_add]
      exact ih i

def fits (n b v : ℕ) : Bool := v &&& (ones n * b) == v

theorem fits_bound {v n b : ℕ} (hb : b < base) (h : fits n b v = true) (i : ℕ) :
    digit v i ≤ b := by
  have he : v &&& (ones n * b) = v := eq_of_beq h
  have hle (a c : ℕ) : digit (a &&& c) i ≤ digit c i := by
    simp only [digit, base, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
      ← Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.and_assoc]
    exact Nat.and_le_right
  have hc (j : ℕ) : b * digit (ones n) j ≤ b := by
    simpa using Nat.mul_le_mul_left b (digit_ones n j)
  have hh := hle v (ones n * b)
  rw [he, mul_comm, digit_scale (fun j => lt_of_le_of_lt (hc j) hb)] at hh
  exact hh.trans (hc i)

end FQHEResearch.ChargedB06
