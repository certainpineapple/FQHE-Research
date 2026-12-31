import FQHEResearch.PairedH03Series

/-! The shifted Durfee rectangle identity (R.7), by telescoping in d. -/
noncomputable section
namespace FQHEResearch.PairedH03
open PowerSeries Finset

def durfee (n d : ℕ) : Series := ∑ r ∈ range (n+1), rectangle d r

theorem durfee_step {j n : ℕ} (hj : j ≤ n) (d : ℕ) :
    coeff ℕ j (durfee n d) = coeff ℕ j (durfee n (d+1)) := by
  have hb : coeff ℕ j (boundary d n) = 0 := by
    rw [boundary, mul_assoc, coeff_X_pow_mul', if_neg]
    nlinarith
  have he := congrArg (coeff ℕ j) (rectangle_sum d n)
  rw [map_add, hb, add_zero] at he
  exact he

theorem durfee_stable {j n : ℕ} (_hj : j ≤ n) (d : ℕ) (hd : j ≤ d) :
    coeff ℕ j (durfee n d) = coeff ℕ j unrestricted := by
  rw [durfee,map_sum, sum_eq_single 0]
  · simp only [rectangle, zero_mul, zero_add, pow_zero, one_mul, show parts 0 = 1 from rfl]
    exact parts_eq hd
  · intro r _ hr
    rw [rectangle, mul_assoc, coeff_X_pow_mul', if_neg]
    have := Nat.le_mul_of_pos_left (r+d) (show 0 < r by omega)
    omega
  · simp

/-- Any finite cut at or past the requested coefficient is exact. -/
theorem durfee_identity {j n : ℕ} (hj : j ≤ n) (d : ℕ) :
    coeff ℕ j (durfee n d) = coeff ℕ j unrestricted := by
  have hi (k : ℕ) : coeff ℕ j (durfee n d) = coeff ℕ j (durfee n (d+k)) := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (durfee_step hj _)
  exact (hi j).trans (durfee_stable hj _ (by omega))

theorem durfee_two {j n : ℕ} (hj : j ≤ n) (d : ℕ) :
    coeff ℕ j (unrestricted * durfee n d) = coeff ℕ j (unrestricted^2) := by
  rw [pow_two, coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  have := mem_antidiagonal.mp hp
  rw [durfee_identity (show p.2 ≤ n by omega)]

theorem rectangle_two {j n : ℕ} (hj : j ≤ n) (d e : ℕ) :
    (∑ r ∈ range (n+1), coeff ℕ j
      (X^(e+r*(r+d)) * (unrestricted * (parts r * parts (r+d))))) =
        coeff ℕ j (X^e * unrestricted^2) := by
  have he : coeff ℕ j (X^e * unrestricted^2) =
      coeff ℕ j (X^e * (unrestricted * durfee n d)) := by
    rw [coeff_X_pow_mul', coeff_X_pow_mul', durfee_two (show j-e ≤ n by omega)]
  rw [he, durfee, mul_sum, mul_sum, map_sum]
  apply sum_congr rfl
  intro i _
  rw [rectangle, pow_add]
  congr 1
  ring

end FQHEResearch.PairedH03
