import FQHEResearch.LaughlinE03High
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! Algebraic integration by parts for the high-orbital functional.
The error vanishes on multiples of Z and on all lower degrees. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
variable {s : ℕ} {Z : Polynomial R}

theorem euler_deg (p : Polynomial R) : (X * derivative p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, coeff_eq_zero_of_natDegree_lt hj, zero_mul]

theorem euler_pow (i : ℕ) :
    X * derivative ((X : Polynomial R)^i) = (i : Polynomial R) * X^i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [derivative_pow_succ, derivative_X, mul_one, pow_succ]
    simp only [Nat.cast_succ, map_add, map_one, map_natCast]
    ring

variable [Nontrivial R]

def residue (s : ℕ) (Z : Polynomial R) : Polynomial R →ₗ[R] R :=
  (high (2*s) (Z*Z)).comp (LinearMap.mulLeft R Z)

theorem residue_mul (h : Full s Z) (p : Polynomial R) :
    residue s Z (Z * p) = p.coeff 0 := by
  change high (2*s) (Z*Z) (Z * (Z * p)) = _
  rw [← mul_assoc, high_mul h.square]

theorem residue_zero (h : Full s Z) (p : Polynomial R) (hp : p.natDegree < s) :
    residue s Z p = 0 := by
  exact high_zero h.square (Z*p) (natDegree_mul_le.trans_lt
    (by have := h.deg; omega))

theorem residue_top (h : Full s Z) : residue s Z (X^s) = 1 := by
  change high (2*s) (Z*Z) (Z * X^s) = _
  rw [mul_comm Z (X^s), high_small h.square _
    ((deg_shift s h.deg).trans (by omega)), two_mul, coeff_X_pow_mul, h.lead]

theorem parts (h : Full s Z) (p : Polynomial R) :
    high (2*s) (Z*Z) (X * derivative Z * p) = residue s Z (X * derivative p) := by
  have hsmall (r : Polynomial R) (hr : r.degree < Z.degree) :
      high (2*s) (Z*Z) (X * derivative Z * r) = residue s Z (X * derivative r) := by
    by_cases hr0 : r = 0
    · simp [hr0]
    have hl := natDegree_lt_natDegree hr0 hr
    have hz := h.deg
    rw [residue_zero h _ ((euler_deg _).trans_lt (by omega)), high_zero h.square]
    exact natDegree_mul_le.trans_lt ((Nat.add_le_add_right ((euler_deg Z).trans hz)
      r.natDegree).trans_lt (by omega))
  have hmul (r : Polynomial R) :
      high (2*s) (Z*Z) (X * derivative Z * (Z*r)) =
        residue s Z (X * derivative (Z*r)) := by
    have he : X * derivative (Z*r) = X * derivative Z * r + Z * (X * derivative r) := by
      rw [derivative_mul]; ring
    rw [he, map_add, residue_mul h, coeff_X_mul_zero, add_zero]
    change _ = high (2*s) (Z*Z) (Z * (X * derivative Z * r))
    congr 1
    ring
  rw [← p.modByMonic_add_div h.monic]
  rw [map_add, mul_add, mul_add, map_add, map_add, hmul,
    hsmall _ (degree_modByMonic_lt _ h.monic)]

end FQHEResearch.LaughlinE03