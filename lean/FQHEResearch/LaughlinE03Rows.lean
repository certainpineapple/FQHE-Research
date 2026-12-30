import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.LinearAlgebra.Matrix.Block

/-! Matrices of finite coefficient rows. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]

def rows (n : ℕ) (p : ℕ → Polynomial R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (p i.val).coeff j.val

theorem rows_congr {n : ℕ} {p q : ℕ → Polynomial R} (h : ∀ i < n, p i = q i) :
    rows n p = rows n q := by
  ext i j
  simp only [rows, Matrix.of_apply, h i.val i.isLt]

theorem rows_mono (n : ℕ) : rows n (fun i => X ^ i : ℕ → Polynomial R) = 1 := by
  ext i j
  simp [rows, coeff_X_pow, Matrix.one_apply, eq_comm, Fin.val_inj]

theorem det_tri_low {n : ℕ} {p : ℕ → Polynomial R}
    (hm : ∀ i < n, (p i).natDegree ≤ i) (hc : ∀ i < n, (p i).coeff i = 1) :
    (rows n p).det = 1 := by
  rw [det_of_lowerTriangular]
  · exact Finset.prod_eq_one fun i _ => hc i.val i.isLt
  · intro i j h
    exact coeff_eq_zero_of_natDegree_lt ((hm _ i.isLt).trans_lt h)

theorem det_tri_high {n : ℕ} {p : ℕ → Polynomial R}
    (hm : ∀ i < n, ∀ j < i, (p i).coeff j = 0) (hc : ∀ i < n, (p i).coeff i = 1) :
    (rows n p).det = 1 := by
  rw [det_of_upperTriangular]
  · exact Finset.prod_eq_one fun i _ => hc i.val i.isLt
  · intro i j h
    exact hm _ i.isLt _ h

/-- The last block starts in column k. -/
theorem det_tail {k l : ℕ} (p q : ℕ → Polynomial R)
    (hp : ∀ i < l, p (k+i) = X^k * q i) :
    (rows (k+l) p).det = (rows k p).det * (rows l q).det := by
  let B : Matrix (Fin k) (Fin l) R := Matrix.of (fun i j => (p i.val).coeff (k+j.val))
  have he : (rows (k+l) p).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (rows k p) B 0 (rows l q) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · rfl
    · change (p (k+i.val)).coeff j.val = 0
      rw [hp _ i.isLt, coeff_X_pow_mul', if_neg (by omega)]
    · change (p (k+i.val)).coeff (k+j.val) = _
      rw [hp _ i.isLt, add_comm k, coeff_X_pow_mul]
      rfl
  rw [← det_submatrix_equiv_self finSumFinEquiv, he, det_fromBlocks_zero₂₁]

/-- The first k rows have no entries beyond column k−1. -/
theorem det_head {k l : ℕ} (p q : ℕ → Polynomial R)
    (hp : ∀ i < k, (p i).natDegree < k)
    (hq : ∀ i < l, ∀ j < l, (p (k+i)).coeff (k+j) = (q i).coeff j) :
    (rows (k+l) p).det = (rows k p).det * (rows l q).det := by
  let B : Matrix (Fin l) (Fin k) R := Matrix.of (fun i j => (p (k+i.val)).coeff j.val)
  have he : (rows (k+l) p).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (rows k p) 0 B (rows l q) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt ((hp _ i.isLt).trans_le (Nat.le_add_right _ j.val))
    · rfl
    · exact hq _ i.isLt _ j.isLt
  rw [← det_submatrix_equiv_self finSumFinEquiv, he, det_fromBlocks_zero₁₂]

end FQHEResearch.LaughlinE03