import FQHEResearch.LaughlinE03Mixed

/-! The isotropic half of the confluent basis. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
variable {S : Polynomial R →ₗ[R] R} {Z G : Polynomial R} {s : ℕ}

def familyL (s : ℕ) (Z : Polynomial R) (i : Fin (s+1)) : Polynomial R :=
  if i.val < s then X^(i.val+2) * Z else Z

def familyR (s : ℕ) (Z G : Polynomial R) (i : Fin (s+1)) : Polynomial R :=
  if i.val < s then X^(s-1-i.val) * (G*G) else X * Z

theorem wr_factor (S : Polynomial R →ₗ[R] R) (Z A K : Polynomial R) :
    wr S (A*Z) (K*Z) = S (Z*Z * (derivative A*K - A*derivative K)) := by
  rw [wr, derivative_mul, derivative_mul]
  congr 1
  ring

theorem wr_vanish (h : ∀ p, S (Z*Z * p) = p.coeff 0) (i : ℕ) (K : Polynomial R) :
    wr S (X^(i+2)*Z) (K*Z) = 0 := by
  rw [wr_factor, h, coeff_sub, mul_coeff_zero, mul_coeff_zero, derivative_pow_succ,
    derivative_X, mul_one, mul_coeff_zero, coeff_X_pow, coeff_X_pow]
  simp

theorem wr_skew (S : Polynomial R →ₗ[R] R) (A B : Polynomial R) :
    wr S A B = -wr S B A := by
  rw [wr, wr, ← map_neg]
  congr 1
  ring

theorem isotropic (h : ∀ p, S (Z*Z * p) = p.coeff 0) (i j : Fin (s+1)) :
    wr S (familyL s Z i) (familyL s Z j) = 0 := by
  unfold familyL
  split_ifs
  · exact wr_vanish h _ _
  · simpa using wr_vanish h i.val 1
  · rw [wr_skew]
    simp [show wr S (X^(j.val+2)*Z) Z = 0 by simpa using wr_vanish h j.val 1]
  · simp [wr, mul_comm]

theorem center_wr (h : ∀ p, S (Z*Z * p) = p.coeff 0) : wr S Z (X*Z) = -1 := by
  simpa using (wr_factor S Z 1 X).trans (h _)

def mixedMat (s : ℕ) (Z G : Polynomial R) : Matrix (Fin s) (Fin s) R :=
  Matrix.of fun r k => residue s Z (opRow G r.val * X^(s-k.val))

theorem mixed_det [Nontrivial R] (hz : Full s Z) (h : ∀ p, S (Z*Z * p) = p.coeff 0)
    (hs : ∀ p, S (G*p) = high (2*s) (Z*Z) p) :
    (Matrix.of fun i j => wr S (familyL s Z i) (familyR s Z G j)).det =
      -(mixedMat s Z G).det := by
  let M := Matrix.of fun i j => wr S (familyL s Z i) (familyR s Z G j)
  let C : Matrix (Fin 1) (Fin s) R := Matrix.of fun _ j => M (Fin.last _) j.castSucc
  have he : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (mixedMat s Z G) 0 C (Matrix.of fun _ _ : Fin 1 => (-1:R)) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change wr S (familyL s Z i.castSucc) (familyR s Z G j.castSucc) = _
      simp only [familyL, familyR, Fin.coe_castSucc, if_pos i.isLt, if_pos j.isLt,
        mixed_row hz hs, mixedMat, Matrix.of_apply, show s-1-j.val+1 = s-j.val by omega]
      rfl
    · have : j.val = 0 := by omega
      change wr S (familyL s Z i.castSucc) (familyR s Z G (Fin.natAdd s j)) = 0
      simp [familyL, familyR, i.isLt, this, wr_vanish h]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · change wr S (familyL s Z (Fin.natAdd s i)) (familyR s Z G (Fin.natAdd s j)) = -1
      simp [familyL, familyR, center_wr h]
  change M.det = _
  rw [← det_submatrix_equiv_self finSumFinEquiv, he, det_fromBlocks_zero₁₂]
  simp [Matrix.det_fin_one]

end FQHEResearch.LaughlinE03