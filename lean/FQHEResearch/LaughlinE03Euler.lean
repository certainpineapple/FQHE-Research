import FQHEResearch.LaughlinE03Square

/-! The differential identity for a square gives a two-term relation modulo
its earlier coefficients. It will control both colon ideals simultaneously. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial

private theorem coeff_euler (p : Polynomial P) (i : ℕ) :
    (X * derivative p).coeff i = p.coeff i * (i : P) := by
  cases i with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

private theorem triple (s n : ℕ) :
    ∑ i ∈ Finset.range (n+1),
      ((i : P) - 2 * ((n-i : ℕ) : P)) * (q s i * z s (n-i)) = 0 := by
  have he : X * derivative (Z s * Z s) * Z s -
      ((Z s * Z s) * (X * derivative (Z s)) + (Z s * Z s) * (X * derivative (Z s))) = 0 := by
    rw [derivative_mul]; ring
  have hc := congrArg (fun p : Polynomial P => p.coeff n) he
  dsimp only at hc
  rw [coeff_sub, coeff_add, coeff_prod, coeff_prod, coeff_zero] at hc
  simp only [coeff_euler,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at hc
  refine Eq.trans (Finset.sum_congr rfl ?_) hc
  intro i _
  unfold q z
  ring

theorem euler (s m : ℕ) :
    ((m : P) - 2) * (q s m * z s 1) +
      ((m : P) + 1) * (q s (m+1) * z s 0) ∈ I s m := by
  have h := triple s (m+1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, Nat.add_sub_cancel_left,
    Nat.cast_one, Nat.cast_succ, Nat.cast_zero, mul_zero, mul_one, sub_zero, add_assoc] at h
  rw [eq_neg_of_add_eq_zero_right h]
  refine (I s m).neg_mem (Submodule.sum_mem _ ?_)
  intro i hi
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (q_mem s (Finset.mem_range.mp hi)))

theorem first_mul (s m : ℕ) (hm : 0 < m) : q s m * z s 0 ∈ I s m := by
  cases m with
  | zero => omega
  | succ m =>
    have h := I_mono s m (Nat.le_succ m) (euler s m)
    have ht := ((I s (m+1)).add_mem_iff_right (Ideal.mul_mem_left _ ((m : P) - 2)
      (Ideal.mul_mem_right (z s 1) _ (q_mem s (Nat.lt_succ_self m))))).mp h
    rw [← Nat.cast_succ] at ht
    exact ((I s (m+1)).unit_mul_mem_iff_mem (cast_unit (by omega))).mp ht

theorem last_to_first {s m : ℕ} (f : P) (h : f * z s 1 * q s m ∈ I s m) :
    f * q s (m+1) * z s 0 ∈ I s m := by
  have he := (I s m).mul_mem_left f (euler s m)
  rw [mul_add, show f * (((m : P) - 2) * (q s m * z s 1)) =
      ((m : P) - 2) * (f * z s 1 * q s m) by ring,
    show f * (((m : P) + 1) * (q s (m+1) * z s 0)) =
      ((m : P) + 1) * (f * q s (m+1) * z s 0) by ring] at he
  have hm := ((I s m).add_mem_iff_right (Ideal.mul_mem_left _ _ h)).mp he
  rw [← Nat.cast_succ] at hm
  exact ((I s m).unit_mul_mem_iff_mem (cast_unit (by omega))).mp hm

end FQHEResearch.LaughlinE03