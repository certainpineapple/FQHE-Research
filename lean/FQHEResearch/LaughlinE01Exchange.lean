import FQHEResearch.LaughlinE01Basic

/-! Polynomial divided differences for one pair of particle labels. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin
variable {s : ℕ} {i j : Fin s}

local instance : NoZeroDivisors (P s) := finiteMvPolynomial_noZeroDivisors ℂ s

theorem pair_ne (h : i ≠ j) : (X i - X j : P s) ≠ 0 :=
  sub_ne_zero.mpr (fun e => h (X_injective e))

theorem exchange_dvd (i j : Fin s) (p : P s) :
    (X i - X j) ∣ (X i : P s) * (p - rename (swap i j) p) := by
  apply dvd_mul_of_dvd_right
  apply chargedDifference_dvd_of_rename_zero j i
  have h : chargedCollapse j i ∘ swap i j = chargedCollapse j i := by
    funext k
    by_cases hk : k = i
    · subst k; simp [chargedCollapse]
    by_cases hj : k = j
    · subst k; simp [chargedCollapse]
    simp [swap_apply_of_ne_of_ne hk hj]
  rw [map_sub, rename_rename, h, sub_self]

/-- xᵢ(1 − sᵢⱼ)/(xᵢ − xⱼ). -/
def exchange (i j : Fin s) (p : P s) : P s :=
  if i = j then 0 else (exchange_dvd i j p).choose

theorem exchange_eq (i j : Fin s) (p : P s) :
    (X i - X j) * exchange i j p = X i * (p - rename (swap i j) p) := by
  by_cases h : i = j
  · subst j; simp
  rw [exchange, if_neg h, ← (exchange_dvd i j p).choose_spec]

theorem exchange_add (i j : Fin s) (p q : P s) :
    exchange i j (p+q) = exchange i j p + exchange i j q := by
  by_cases h : i = j
  · simp [exchange, h]
  apply mul_left_cancel₀ (pair_ne h)
  rw [mul_add (X i - X j), exchange_eq, exchange_eq, exchange_eq, map_add]
  ring

theorem exchange_smul (i j : Fin s) (c : ℂ) (p : P s) :
    exchange i j (c • p) = c • exchange i j p := by
  by_cases h : i = j
  · simp [exchange, h]
  apply mul_left_cancel₀ (pair_ne h)
  rw [exchange_eq, mul_smul_comm, exchange_eq, map_smul, ← smul_sub, mul_smul_comm]

theorem exchange_swap (h : i ≠ j) (p : P s) :
    exchange i j (rename (swap i j) p) = -exchange i j p := by
  apply mul_left_cancel₀ (pair_ne h)
  rw [exchange_eq, mul_neg, exchange_eq, rename_rename]
  have he : swap i j ∘ swap i j = id := by funext k; simp
  rw [he, rename_id_apply]
  ring

theorem exchange_compl (h : i ≠ j) (p : P s) :
    exchange j i p = p - rename (swap i j) p - exchange i j p := by
  apply mul_left_cancel₀ (pair_ne h.symm)
  rw [exchange_eq, swap_comm j i, ← neg_sub (X i : P s) (X j), neg_mul,
    mul_sub (X i - X j), exchange_eq]
  ring

/-- Move t units from i to j. -/
def move (q : Exp s) (i j : Fin s) (t : ℕ) : Exp s :=
  fun k => if k = i then q i - t else if k = j then q j + t else q k

@[simp] theorem move_zero (q : Exp s) (i j : Fin s) : move q i j 0 = q := by
  funext k
  unfold move
  split_ifs <;> subst_vars <;> simp

theorem move_end (q : Exp s) (h : q j ≤ q i) :
    move q i j (q i - q j) = q ∘ swap i j := by
  funext k
  by_cases hi : k = i
  · subst k; simp [move]; omega
  by_cases hj : k = j
  · subst k; simp [move, hi]; omega
  simp [move, hi, hj, swap_apply_of_ne_of_ne hi hj]

theorem shift_mono (q : Exp s) (h : i ≠ j) (t : ℕ) (ht : t < q i) :
    X i * mono (move q i j (t+1)) = X j * mono (move q i j t) := by
  simp only [X, mono, monomial_mul]
  congr 2
  ext k
  by_cases hi : k = i
  · subst k; simp [idx, move, h, Ne.symm h]; omega
  by_cases hj : k = j
  · subst k; simp [idx, move, Ne.symm h, h]; omega
  simp [idx, move, hi, hj, Ne.symm hi, Ne.symm hj]

theorem exchange_mono (q : Exp s) (h : i ≠ j) (hle : q j ≤ q i) :
    exchange i j (mono q) =
      ∑ t ∈ Finset.range (q i - q j), mono (move q i j t) := by
  apply mul_left_cancel₀ (pair_ne h)
  rw [exchange_eq, rename_mono, show (swap i j).symm = swap i j from rfl,
    ← move_end q hle, Finset.mul_sum]
  have he (t : ℕ) (ht : t ∈ Finset.range (q i - q j)) :
      (X i - X j) * mono (move q i j t) =
        X i * mono (move q i j t) - X i * mono (move q i j (t+1)) := by
    rw [sub_mul, shift_mono q h t (by simp at ht; omega)]
  rw [Finset.sum_congr rfl he,
    Finset.sum_range_sub' (fun t => X i * mono (move q i j t)), move_zero, mul_sub]

end FQHEResearch.Laughlin
