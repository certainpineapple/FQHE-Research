import FQHEResearch.LaughlinE03Residue

/-! The mixed confluent entries. A single integration by parts changes
the inverse kernel into a first-order differential operator. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]

def wr (S : Polynomial R →ₗ[R] R) (p q : Polynomial R) := S (derivative p * q - p * derivative q)

def opRow (G : Polynomial R) (r : ℕ) :=
  X^r * (((2*r+3 : ℕ) : Polynomial R) * G - X * derivative G)

variable {s : ℕ} {Z G : Polynomial R} {S : Polynomial R →ₗ[R] R} [Nontrivial R]

theorem mixed (hz : Full s Z) (hs : ∀ p, S (G*p) = high (2*s) (Z*Z) p)
    (A K : Polynomial R) :
    wr S (X * A * Z) (K * (G*G)) =
      residue s Z ((A + 2 * X * derivative A) * K * G - X * A * K * derivative G) := by
  let f := A * K * G
  let t := (A + 2 * X * derivative A) * K * G - X * A * K * derivative G
  have he : derivative (X * A * Z) * (K * (G * G)) - X * A * Z * derivative (K * (G*G)) =
      G * (Z * t + X * derivative Z * f - Z * (X * derivative f)) := by
    unfold f t
    simp only [derivative_mul, derivative_X]
    ring
  rw [wr, he, hs, map_sub, map_add, parts hz]
  change residue s Z t + _ - residue s Z (X * derivative f) = residue s Z t
  rw [add_sub_cancel_right]

theorem mixed_row (hz : Full s Z) (hs : ∀ p, S (G*p) = high (2*s) (Z*Z) p)
    (r j : ℕ) :
    wr S (X^(r+2) * Z) (X^j * (G*G)) = residue s Z (opRow G r * X^(j+1)) := by
  rw [pow_succ' X (r+1), mixed hz hs, mul_assoc (2 : Polynomial R), euler_pow]
  congr 1
  simp only [opRow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ]
  ring

omit [Nontrivial R] in
theorem opRow_coeff (G : Polynomial R) (r j : ℕ) :
    (opRow G r).coeff j =
      if r ≤ j then (((2*r+3 : ℕ) : R) - ((j-r : ℕ) : R)) * G.coeff (j-r) else 0 := by
  have h (i : ℕ) : (X * derivative G).coeff i = G.coeff i * (i : R) := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
  rw [opRow, coeff_X_pow_mul']
  simp only [coeff_sub, coeff_natCast_mul, h, sub_mul, mul_comm (G.coeff _)]

omit [Nontrivial R] in
theorem opRow_deg {a : ℕ} (hg : G.natDegree ≤ a) (r : ℕ) : (opRow G r).natDegree ≤ r+a := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [opRow_coeff, coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by omega : a < j-r))]
  simp

end FQHEResearch.LaughlinE03