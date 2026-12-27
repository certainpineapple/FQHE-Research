import FQHEResearch.LaughlinE01Occupation
import Mathlib.Analysis.Complex.Basic

/-! Occupation amplitudes, invertible normalization and reduced density. -/

open MvPolynomial Equiv Matrix
open scoped ComplexOrder
noncomputable section
namespace FQHEResearch.Laughlin

variable {N a b m A B : ℕ} {d : ℤ}

theorem block_rows (e : Layout N a b) (m A B : ℕ) (d : ℤ) : Rows (block e m A B d) := by
  intro x i j hij y
  have h := slice_swap e m (flip (flux m N) y.val) hij
  have he := congrArg (coeff (idx x.val)) h
  rw [read_rename, coeff_C_mul, slice, coeff_separate, coeff_separate] at he
  exact he

theorem block_columns (e : Layout N a b) (hcut : A+B = flux m N+1) (d : ℤ) :
    Rows (block e m A B d)ᵀ := by
  intro y i j hij x
  have h := block_rows (opposite e) m B A d y i j hij x
  rw [block_reflect e hcut, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm ((-1 : ℂ)^m)] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (parity_ne _)) h

def occupationBlock (e : Layout N a b) (m A B : ℕ) (d : ℤ) :
    Matrix (Occupation m a A d) (Occupation m b B d) ℂ :=
  (block e m A B d).submatrix Subtype.val Subtype.val

theorem occupation_rank (e : Layout N a b) (hcut : A+B = flux m N+1) (d : ℤ) :
    (occupationBlock e m A B d).rank = (block e m A B d).rank := by
  have h : Rows (pick (block e m A B d))ᵀ :=
    fun y i j hij x => block_columns e hcut d y i j hij x.val
  rw [← rank_transpose]
  exact h.pick_rank.trans ((rank_transpose _).trans (block_rows e m A B d).pick_rank)

/-- Any nonzero single-side normalization factors, including the
occupation multiplicities and the sphere orbital weights. -/
def amplitudes (e : Layout N a b)
    (u : Occupation m a A d → ℂ) (v : Occupation m b B d → ℂ) :=
  Matrix.of fun x y => u x * occupationBlock e m A B d x y * v y

def density (e : Layout N a b)
    (u : Occupation m a A d → ℂ) (v : Occupation m b B d → ℂ) :=
  amplitudes e u v * (amplitudes e u v)ᴴ

theorem amplitudes_rank (e : Layout N a b) (hcut : A+B = flux m N+1)
    {u : Occupation m a A d → ℂ} {v : Occupation m b B d → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (amplitudes e u v).rank = (block e m A B d).rank := by
  classical
  have h : amplitudes e u v = diagonal u * occupationBlock e m A B d * diagonal v := by
    ext x y
    rw [mul_diagonal, diagonal_mul]
    rfl
  rw [h, rank_mul_eq_left_of_isUnit_det, rank_mul_eq_right_of_isUnit_det, occupation_rank e hcut]
  · rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hu i)
  · rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hv j)

theorem density_rank (e : Layout N a b) (hcut : A+B = flux m N+1)
    {u : Occupation m a A d → ℂ} {v : Occupation m b B d → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (density e u v).rank = (block e m A B d).rank := by
  rw [density, rank_self_mul_conjTranspose, amplitudes_rank e hcut hu hv]

theorem amplitudes_rank_le (e : Layout N a b) (hm : 0 < m) (hcut : A+B = flux m N+1)
    {u : Occupation m a A d → ℂ} {v : Occupation m b B d → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (amplitudes e u v).rank ≤ min (count a (width m a A) d) (count b (width m b B) d) := by
  rw [amplitudes_rank e hcut hu hv]
  exact block_rank_le e hm hcut d

/-- E01, formula (X.3), in the occupation basis. -/
theorem density_rank_le (e : Layout N a b) (hm : 0 < m) (hcut : A+B = flux m N+1)
    {u : Occupation m a A d → ℂ} {v : Occupation m b B d → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (density e u v).rank ≤ min (count a (width m a A) d) (count b (width m b B) d) := by
  rw [density_rank e hcut hu hv]
  exact block_rank_le e hm hcut d

end FQHEResearch.Laughlin
