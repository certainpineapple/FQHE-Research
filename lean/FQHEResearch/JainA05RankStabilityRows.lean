import FQHEResearch.JainA05RankStabilityWeights
import Mathlib.Data.PNat.Basic

/-! Paper I, §11. The finite closed-shell rows of Eq. (min:ebase).
Indices 0 through n-2 are e_i, indices n-1 through 2n-2 are d_i,
and the last index is (p(2n-1)+n)e_{n-1} - d_n. -/

open Matrix
namespace FQHEResearch.JainA05RankStability.Exterior

variable {n p D : ℕ}

def rowWeight (i : Fin (2*n)) : ℕ :=
  if i.val+1 < n then i.val+1 else i.val+1-n

/-- Right composition by z^(-j), discarding negative row indices.
The special last column can feed both ordinary row families. -/
noncomputable def down (n p : ℕ) (j : ℕ+) : Matrix (Fin (2*n)) (Fin (2*n)) ℂ :=
  Matrix.of fun a b =>
    if rowWeight a + j.val = rowWeight b then
      if b.val+1 = 2*n then
        if a.val+1 < n then ((p*(2*n-1)+n : ℕ) : ℂ) else -1
      else if (a.val+1 < n ↔ b.val+1 < n) then 1 else 0
    else 0

/-- Positive composition on ordinary rows, truncated before the boundary.
Only the low-weight part of this matrix is used. -/
noncomputable def up (n : ℕ) (j : ℕ+) : Matrix (Fin (2*n)) (Fin (2*n)) ℂ :=
  Matrix.of fun a b =>
    if rowWeight b + j.val = rowWeight a ∧ rowWeight a < n ∧
      (a.val+1 < n ↔ b.val+1 < n) then 1 else 0

theorem down_trace (n p : ℕ) (j : ℕ+) : (down n p j).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hj : rowWeight i + j.val ≠ rowWeight i := ne_of_gt (Nat.lt_add_of_pos_right j.2)
  simp only [Matrix.diag_apply, down, Matrix.of_apply, if_neg hj]

theorem down_real (n p : ℕ) (j : ℕ+) (a b : Fin (2*n)) :
    star (down n p j a b) = down n p j a b := by
  simp only [down, Matrix.of_apply]
  split_ifs <;> simp

theorem down_transpose_weight (n p : ℕ) (j : ℕ+) (a b : Fin (2*n))
    (h : (down n p j)ᵀ a b ≠ 0) : rowWeight a = rowWeight b + j.val := by
  simp only [Matrix.transpose_apply, down, Matrix.of_apply] at h
  split at h
  · exact Eq.symm (by assumption)
  · exact False.elim (h rfl)

theorem down_transpose_low (p : ℕ) (j : ℕ+) (a b : Fin (2*n)) (ha : rowWeight a < n) :
    (down n p j)ᵀ a b = up n j a b := by
  have hlast : a.val+1 ≠ 2*n := by
    unfold rowWeight at ha
    split at ha <;> omega
  simp only [Matrix.transpose_apply, down, up, Matrix.of_apply, ha, hlast, if_false,
    true_and, ← ite_and, iff_comm (a := b.val+1 < n)]

/-- The boundary combination never enters a contributing positive
word: every intermediate row weight is at most the final weight D. -/
theorem closed_shell_covector (p : ℕ) (hn : D < n) (u : List ℕ+)
    (v : Finset (Fin (2*n)) → ℂ) (hv : ∀ s, v s ≠ 0 → weight rowWeight s ≤ D) :
    (word (fun j => (down n p j)ᵀ) u)ᵀ *ᵥ v = (word (up n) u)ᵀ *ᵥ v :=
  low_covector PNat.val (down_transpose_weight n p)
    (fun j a b ha => down_transpose_low p j a b (lt_of_le_of_lt ha hn)) u v hv

/-- Projected tensor equation with literal finite-row shifts. The
slice proof's shell bound implies D < n. No sign or positivity of
the covector is assumed. -/
theorem closed_shell_vanishes {M : Type*} [Fintype M] (p : ℕ) (hn : D < n)
    (parts : M → List ℕ+) (z : M → ℕ) (v : Finset (Fin (2*n)) → ℂ)
    (hv : ∀ s, v s ≠ 0 → weight rowWeight s ≤ D)
    (h : complement v + ∑ m, ((-(p : ℂ))^(parts m).length / (z m : ℂ)) •
      (word (down n p) (parts m) *ᵥ complement ((word (up n) (parts m))ᵀ *ᵥ v)) = 0) :
    v = 0 := by
  apply paired_shifts_vanish p parts z (down n p) (down_trace n p) (down_real n p) v
  simpa only [fun u => closed_shell_covector p hn u v hv] using h

end FQHEResearch.JainA05RankStability.Exterior
