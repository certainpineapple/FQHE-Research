import Mathlib.Data.Nat.Choose.Basic

/-! Appendix E, (52)–(55). Encode the relation count by r = M+1, so
r = 0 covers the formal M = -1 boundary. Expand (1-x+x²) as (1-x)+x².
Each factor either leaves the binomial coefficient alone or decreases s
by one. This avoids power series and negative exponents entirely. -/

namespace FQHEResearch.LaughlinE03

def F (s r : ℕ) : ℕ → ℕ
  | 0 => if r ≤ 2*s+1 then (s+1).choose (2*s+1-r) else 0
  | j+1 => F s r j + if s = 0 then 0 else F (s-1) r j

theorem F_zero (r j : ℕ) : F 0 r j = if r ≤ 1 then 1 else 0 := by
  induction j with
  | zero =>
    match r with
    | 0 => simp [F]
    | 1 => simp [F]
    | r+2 => simp [F]
  | succ j ih => simp [F, ih]

theorem F_step (s r j : ℕ) : F (s+1) r (j+1) = F (s+1) r j + F s r j := by
  rw [F, if_neg (by omega), Nat.add_sub_cancel]

theorem F_above (s r j : ℕ) (h : 2*s+1 < r) : F s r j = 0 := by
  induction j generalizing s with
  | zero => rw [F, if_neg (by omega)]
  | succ j ih =>
    rw [F, ih s h, ih (s-1) (by omega)]
    simp

theorem F_below (s r j : ℕ) (h : j+r < s) : F s r j = 0 := by
  induction j generalizing s with
  | zero =>
    rw [F, if_pos (by omega)]
    exact Nat.choose_eq_zero_of_lt (by omega)
  | succ j ih =>
    rw [F, ih s (by omega), ih (s-1) (by omega)]
    simp

theorem F_constant (s r j : ℕ) (h : j+r = s) : F s r j = 1 := by
  induction j generalizing s with
  | zero =>
    rw [F, if_pos (by omega), show 2*s+1-r = s+1 by omega, Nat.choose_self]
  | succ j ih =>
    rw [F, F_below s r j (by omega), if_neg (by omega), ih (s-1) (by omega), Nat.zero_add]

private theorem base (s r : ℕ) :
    F (s+2) (r+3) 0 = F (s+1) (r+1) 1 + F s r 0 := by
  rw [F_step]
  by_cases h : 2*s+2 < r
  · rw [F_above _ _ _ (by omega), F_above _ _ _ (by omega),
      F_above _ _ _ (by omega), F_above _ _ _ (by omega)]
  by_cases h0 : r = 2*s+2
  · simp [F, h0, show ¬2*s+2 ≤ 2*s+1 by omega, show 2*s+2+3 = 2*(s+2)+1 by omega,
      show 2*s+2+1 = 2*(s+1)+1 by omega]
  by_cases h1 : r = 2*s+1
  · rw [F_above s (r+1) 0 (by omega)]
    simp only [F, if_pos (show r+3 ≤ 2*(s+2)+1 by omega),
      if_pos (show r+1 ≤ 2*(s+1)+1 by omega), if_pos (show r ≤ 2*s+1 by omega),
      show 2*(s+2)+1-(r+3) = 1 by omega, show 2*(s+1)+1-(r+1) = 1 by omega,
      show 2*s+1-r = 0 by omega, Nat.choose_one_right, Nat.choose_zero_right]
  let k := 2*s-r
  simp only [F, if_pos (show r+3 ≤ 2*(s+2)+1 by omega),
    if_pos (show r+1 ≤ 2*(s+1)+1 by omega), if_pos (show r+1 ≤ 2*s+1 by omega),
    if_pos (show r ≤ 2*s+1 by omega), show 2*(s+2)+1-(r+3) = k+2 by omega,
    show 2*(s+1)+1-(r+1) = k+2 by omega, show 2*s+1-(r+1) = k by omega,
    show 2*s+1-r = k+1 by omega]
  rw [Nat.choose_succ_succ' (s+2) (k+1), Nat.choose_succ_succ' (s+1) k]
  rw [Nat.add_comm (_ + _) ((s+2).choose (k+1+1))]
  exact (Nat.add_assoc _ _ _).symm

theorem F_rec (s r j : ℕ) :
    F (s+2) (r+3) j = F (s+1) (r+1) (j+1) + F s r j := by
  induction j generalizing s with
  | zero => exact base _ _
  | succ j ih =>
    rw [F_step, ih s, F_step s (r+1) (j+1)]
    cases s with
    | zero =>
      have he : F 1 (r+3) j = F 0 (r+1) (j+1) := by
        clear ih
        induction j with
        | zero => simp [F, F_zero]
        | succ j hi =>
          rw [F_step, hi, F_above 0 (r+3) j (by omega), F_zero, F_zero, Nat.add_zero]
      rw [he, F_zero r, F_zero r]
      omega
    | succ s =>
      rw [ih s, F_step s r j]
      omega

end FQHEResearch.LaughlinE03