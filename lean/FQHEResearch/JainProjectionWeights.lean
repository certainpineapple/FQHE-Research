import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace FQHEResearch.JainProjectionWeights

/-- Ordinary normalized spherical monomial integral for the
bidegree (m,a): m! a!/(m+a+1)!. The analytical identification
with the sphere inner product is a separate theorem. -/
noncomputable def sphereNorm (m a : ℕ) : ℝ :=
  (m.factorial : ℝ)*(a.factorial : ℝ)/((m+a+1).factorial : ℝ)

theorem factorial_cast_ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero n

theorem sphereNorm_ne (m a : ℕ) : sphereNorm m a ≠ 0 := by
  unfold sphereNorm
  exact div_ne_zero (mul_ne_zero (factorial_cast_ne m) (factorial_cast_ne a))
    (factorial_cast_ne (m+a+1))

/-- Exact normalized projection ratio for a single conjugate u.
The common multiplier m+a+2 is the degree+2 denominator. -/
theorem sphereNorm_u_scaled (m a : ℕ) :
    ((m : ℝ)+(a : ℝ)+2)*sphereNorm (m+1) a =
      ((m : ℝ)+1)*sphereNorm m a := by
  unfold sphereNorm
  have hi : m+1+a+1 = (m+a+1)+1 := by ac_rfl
  rw [hi, Nat.factorial_succ (m+a+1), Nat.factorial_succ m]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf := factorial_cast_ne (m+a+1)
  have hd : (m : ℝ)+(a : ℝ)+1+1 ≠ 0 := by positivity
  field_simp [hf,hd]
  <;> ring

theorem sphereNorm_v_scaled (m a : ℕ) :
    ((m : ℝ)+(a : ℝ)+2)*sphereNorm m (a+1) =
      ((a : ℝ)+1)*sphereNorm m a := by
  unfold sphereNorm
  have hi : m+(a+1)+1 = (m+a+1)+1 := by ac_rfl
  rw [hi, Nat.factorial_succ (m+a+1), Nat.factorial_succ a]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf := factorial_cast_ne (m+a+1)
  have hd : (m : ℝ)+(a : ℝ)+1+1 ≠ 0 := by positivity
  field_simp [hf,hd]
  <;> ring

theorem sphereNorm_u_ratio (m a : ℕ) :
    sphereNorm (m+1) a/sphereNorm m a =
      ((m : ℝ)+1)/((m : ℝ)+(a : ℝ)+2) := by
  have hd : (m : ℝ)+(a : ℝ)+2 ≠ 0 := by positivity
  apply (div_eq_iff (sphereNorm_ne m a)).2
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hd).2
  simpa only [mul_comm, mul_left_comm, mul_assoc] using sphereNorm_u_scaled m a

theorem sphereNorm_v_ratio (m a : ℕ) :
    sphereNorm m (a+1)/sphereNorm m a =
      ((a : ℝ)+1)/((m : ℝ)+(a : ℝ)+2) := by
  have hd : (m : ℝ)+(a : ℝ)+2 ≠ 0 := by positivity
  apply (div_eq_iff (sphereNorm_ne m a)).2
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hd).2
  simpa only [mul_comm, mul_left_comm, mul_assoc] using sphereNorm_v_scaled m a

/-- Algebraic row weights in Paper I (9). Write k=a+j for input
v exponent, M+1=m+a+1 for the one-conjugate pre-projection degree.
After removing a common M+2, the normalized u projection gives
M+1-k, and the normalized v projection gives k.
These identities are deliberately stated with physical indices
and the exact norm-ratio model. -/
theorem projection_u_weight (M a j : ℕ) (h : a+j ≤ M) :
    ((M : ℝ)+2)*
      (sphereNorm (M-(a+j)+1) (a+j)/sphereNorm (M-(a+j)) (a+j)) =
      (M : ℝ)+1-(a : ℝ)-(j : ℝ) := by
  rw [sphereNorm_u_ratio]
  have hsum : ((M-(a+j) : ℕ) : ℝ)+(a : ℝ)+(j : ℝ) = (M : ℝ) := by
    rw [Nat.cast_sub h, Nat.cast_add]
    ring
  have hden : ((M-(a+j) : ℕ) : ℝ)+((a+j : ℕ) : ℝ)+2 = (M : ℝ)+2 := by
    rw [Nat.cast_add]
    linarith
  rw [hden]
  have hm : (M : ℝ)+2 ≠ 0 := by positivity
  field_simp [hm]
  <;> linarith

theorem projection_v_weight (M a j : ℕ) (hk : 1 ≤ a+j) (h : a+j ≤ M+1) :
    ((M : ℝ)+2)*
      (sphereNorm (M+1-(a+j)) (a+j-1+1)/sphereNorm (M+1-(a+j)) (a+j-1)) =
      (a : ℝ)+(j : ℝ) := by
  rw [sphereNorm_v_ratio]
  have hsum : ((M+1-(a+j) : ℕ) : ℝ)+((a+j-1 : ℕ) : ℝ)+2 =
      (M : ℝ)+2 := by
    simp only [Nat.cast_sub h, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    ring
  rw [hsum]
  have hm : (M : ℝ)+2 ≠ 0 := by positivity
  field_simp [hm] <;>
    simp only [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one] <;> ring

end FQHEResearch.JainProjectionWeights
