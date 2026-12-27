import FQHEResearch.LaughlinE01Physical
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Nonzero singular values counted with multiplicity, via the reduced density. -/

open Matrix
open scoped ComplexOrder Classical
noncomputable section
namespace FQHEResearch.Laughlin

variable {I J : Type} [Fintype I] [Fintype J]

/-- The eigenvalue list is indexed with multiplicities. Extra zero
singular values of a rectangular matrix do not affect this count. -/
def singularCount (M : Matrix I J ℂ) : ℕ :=
  Fintype.card {i // Real.sqrt ((isHermitian_mul_conjTranspose_self M).eigenvalues i) ≠ 0}

theorem singularCount_eq_rank (M : Matrix I J ℂ) : singularCount M = M.rank := by
  have he (i : I) :
      Real.sqrt ((isHermitian_mul_conjTranspose_self M).eigenvalues i) ≠ 0 ↔
        (isHermitian_mul_conjTranspose_self M).eigenvalues i ≠ 0 :=
    not_congr (Real.sqrt_eq_zero (eigenvalues_self_mul_conjTranspose_nonneg M i))
  calc
    _ = (M * Mᴴ).rank := by
      rw [(isHermitian_mul_conjTranspose_self M).rank_eq_card_non_zero_eigs]
      exact Fintype.card_congr (Equiv.subtypeEquivRight he)
    _ = M.rank := rank_self_mul_conjTranspose M

variable {N a b m A B : ℕ} {d : ℤ}

theorem singular_count_le (e : Layout N a b) (hm : 0 < m) (hcut : A+B = flux m N+1)
    {u : Occupation m a A d → ℂ} {v : Occupation m b B d → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    singularCount (amplitudes e u v) ≤ min (count a (width m a A) d) (count b (width m b B) d) := by
  rw [singularCount_eq_rank]
  exact amplitudes_rank_le e hm hcut hu hv

end FQHEResearch.Laughlin
