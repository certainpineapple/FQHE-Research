import FQHEResearch.LaughlinE03Boundary
import FQHEResearch.LaughlinE03Recursion

/-! The filtered Hilbert bound, including all terminal cases of (51). -/

noncomputable section
namespace FQHEResearch.LaughlinE03

theorem choose_free (s k : ℕ) : (k+s).choose s ≤ H s 0 k := by
  induction s generalizing k with
  | zero => simpa using H_pos (s := 0) (m := 0) (by omega) k
  | succ s ih =>
    induction k with
    | zero => simpa using H_pos (s := s+1) (m := 0) (by omega) 0
    | succ k hk =>
      rw [show k+1+(s+1) = k+1+s+1 by omega, Nat.choose_succ_succ',
        show k+1+s = k+(s+1) by omega]
      exact (Nat.add_le_add (by simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k+1)) hk).trans
        (H_free s k)

private theorem end_case (s r j k : ℕ) (hj : j+r = k+s) (hr : r ≤ 2) :
    F s r j ≤ H s (r-1) k := by
  match r with
  | 0 => rw [F_neg, show j = k+s by omega]; exact choose_free _ _
  | 1 => rw [F_free, hj]; exact choose_free _ _
  | 2 =>
    cases k with
    | zero =>
      rw [F_constant s 2 j (by omega)]
      exact H_pos (by omega) _
    | succ k =>
      cases s with
      | zero => rw [F_above _ _ _ (by omega)]; exact Nat.zero_le _
      | succ s =>
        rw [F_square, show j = k+s by omega, show k+s+1 = k+1+s by omega]
        exact (Nat.add_le_add (choose_free s (k+1)) (choose_free s k)).trans (H_square s k)

/-- Equation (52) with r = M+1 and j = k+s-M-1. -/
theorem hilbert_bound (s r j k : ℕ) (hj : j+r = k+s) :
    F s r j ≤ H s (r-1) k := by
  induction r using Nat.strong_induction_on generalizing s j k with
  | h r ih =>
    by_cases hr : r ≤ 2
    · exact end_case s r j k hj hr
    by_cases hw : 2*s+1 < r
    · rw [F_above _ _ _ hw]; exact Nat.zero_le _
    cases k with
    | zero => rw [F_constant _ _ _ (by omega)]; exact H_pos (by omega) _
    | succ k =>
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ r)
      by_cases hs : s < 2
      · have he : s = 1 := by omega
        have ht : r = 0 := by omega
        subst s r
        have he : F 1 3 j = 1 := by
          clear hj
          induction j with
          | zero => simp [F]
          | succ j hj => rw [F_step, hj, F_above 0 3 j (by omega), Nat.add_zero]
        rw [he]; exact H_pos (by omega) _
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ s)
      rw [F_rec]
      exact (Nat.add_le_add (ih (r+1) (by omega) (s+1) (j+1) (k+1) (by omega))
        (ih r (by omega) s j k (by omega))).trans (H_rec s r k)

/-- The quotient-ring lower bound in (56). -/
theorem matched_bound (a b : ℕ) (hn : 1 ≤ a+b) (hm : 2 ≤ 2*a+b) :
    (a+b).choose a ≤ H (a+b-1) (2*a+b-2) a := by
  have he := hilbert_bound (a+b-1) (2*a+b-1) 0 a (by omega)
  rw [F, if_pos (by omega), show a+b-1+1 = a+b by omega,
    show 2*(a+b-1)+1-(2*a+b-1) = b by omega, ← Nat.choose_symm_add] at he
  exact he

end FQHEResearch.LaughlinE03