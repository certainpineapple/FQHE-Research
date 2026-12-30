import FQHEResearch.LaughlinE03Count

/-! Binomial formulas at M = -1, 0, 1, respectively. -/

namespace FQHEResearch.LaughlinE03

theorem F_neg (s j : ℕ) : F s 0 j = j.choose s := by
  induction j generalizing s with
  | zero =>
    cases s with
    | zero => simp [F]
    | succ s => rw [F_below _ _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  | succ j ih =>
    cases s with
    | zero => simp [F_zero]
    | succ s =>
      rw [F_step, ih, ih, Nat.choose_succ_succ', Nat.add_comm]

theorem F_free (s j : ℕ) : F s 1 j = (j+1).choose s := by
  induction j generalizing s with
  | zero =>
    match s with
    | 0 => simp [F]
    | 1 => simp [F, Nat.choose]
    | s+2 => rw [F_below _ _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  | succ j ih =>
    cases s with
    | zero => simp [F_zero]
    | succ s =>
      rw [F_step, ih, ih, Nat.choose_succ_succ' (j+1) s, Nat.add_comm]

theorem F_square (s j : ℕ) : F (s+1) 2 j = (j+1).choose s + j.choose s := by
  induction j generalizing s with
  | zero =>
    match s with
    | 0 => simp [F, Nat.choose]
    | 1 => simp [F, Nat.choose]
    | s+2 =>
      rw [F_below _ _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega : 0+1 < s+2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < s+2)]
  | succ j ih =>
    cases s with
    | zero => rw [F_step, ih, F_zero]; simp
    | succ s =>
      rw [F_step, ih, ih, Nat.choose_succ_succ' (j+1) s, Nat.choose_succ_succ' j s]
      omega

end FQHEResearch.LaughlinE03