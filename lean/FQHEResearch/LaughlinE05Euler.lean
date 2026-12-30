import FQHEResearch.LaughlinE05End

/-! The combination rE − tE' has degree at most r−1. It lowers the
power of the denominator by one without introducing an extra coefficient. -/

namespace FQHEResearch.LaughlinE05
open PowerSeries Finset
open FQHEResearch.LaughlinE04 (Capped)
noncomputable section

variable {R : Type} [CommRing R] {E H : PowerSeries R} {r : ℕ}

def reduced (r : ℕ) (E : PowerSeries R) := C R (r : R) * E - X * derivative R E

theorem euler_coeff (F : PowerSeries R) (d : ℕ) :
    coeff R d (X * derivative R F) = (d : R) * coeff R d F := by
  cases d with
  | zero => simp
  | succ d => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem reduced_coeff (E : PowerSeries R) (r j : ℕ) :
    coeff R j (reduced r E) = ((r : R) - j) * coeff R j E := by
  rw [reduced,map_sub,coeff_C_mul,euler_coeff,sub_mul]

theorem reduced_capped (he : Capped E r) : Capped (reduced r E) (r-1) := by
  intro j hj
  rw [reduced_coeff]
  rcases eq_or_ne r j with h | h
  · rw [h,sub_self,zero_mul]
  · rw [he j (by omega),mul_zero]

theorem reduced_binomial (r : ℕ) :
    reduced (r+1) ((1-X : PowerSeries R)^(r+1)) =
      C R ((r+1 : ℕ) : R) * (1-X)^r := by
  unfold reduced
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, map_sub,
    Derivation.map_one_eq_zero, derivative_X, smul_eq_mul, nsmul_eq_mul,
    map_natCast,pow_succ]
  ring

theorem reduced_mul (he : E*H = 1) (s r : ℕ) :
    C R (s : R) * (reduced r E * H^(s+1)) =
      C R ((s*r : ℕ) : R) * H^s + X * derivative R (H^s) := by
  have hd : derivative R H = -H^2 * derivative R E :=
    (derivative R).leibniz_of_mul_eq_one (by rw [mul_comm,he])
  have hp : E * H^(s+1) = H^s := by rw [pow_succ', ← mul_assoc,he,one_mul]
  rw [reduced,sub_mul,mul_assoc (C R _),hp,Derivation.leibniz_pow,
    hd,smul_eq_mul,nsmul_eq_mul, Nat.cast_mul,map_mul,map_natCast,map_natCast]
  cases s with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel,pow_succ H (n+1),pow_succ H n]; ring

theorem reduced_coeff_mul (he : E*H = 1) (s r d : ℕ) :
    (s : R) * coeff R d (reduced r E * H^(s+1)) =
      ((s*r+d : ℕ) : R) * coeff R d (H^s) := by
  rw [← coeff_C_mul,reduced_mul he,map_add,coeff_C_mul,euler_coeff,
    Nat.cast_add,add_mul]

/-- A coefficient computation for a multiplier capped at b. -/
theorem capped_convolution {b : ℕ} (he : Capped E b) (H : PowerSeries R)
    {d : ℕ} (hd : b ≤ d) : coeff R d (E*H) =
      ∑ j ∈ range (b+1), coeff R j E * coeff R (d-j) H := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  rw [mem_range] at hj
  exact mul_eq_zero_of_left (he j (by omega)) _

end
end FQHEResearch.LaughlinE05
