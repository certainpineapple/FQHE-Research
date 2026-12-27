import FQHEResearch.LaughlinE01Window
import Mathlib.Data.Matrix.Rank

/-! The one-sided bound for any family of residual symmetric polynomials. -/

open MvPolynomial Matrix
noncomputable section
namespace FQHEResearch.Laughlin

variable {s ℓ m : ℕ} {d : ℤ} {I J K : Type}

theorem rank_ker_le [Fintype J] (M : Matrix I J ℂ) (B : Matrix K J ℂ)
    (h : ∀ x, B.mulVec x = 0 → M.mulVec x = 0) : M.rank ≤ B.rank := by
  have hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker M.mulVecLin :=
    fun x hx => h x hx
  have he := Submodule.finrank_mono hker
  have hm := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hb := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  unfold Matrix.rank
  omega

def windowMatrix (m ℓ : ℕ) (d : ℤ) (f : J → P s) : Matrix (Orb m s ℓ d) J ℂ :=
  Matrix.of fun i j => coeff (idx i.val) (Δ s ^ m * f j)

def sampleMatrix (m ℓ : ℕ) (d : ℤ) (f : J → P s) :
    Matrix (Rect s (width m s ℓ) d) J ℂ :=
  Matrix.of fun i j => sample ((m+1)/2) i (f j)

theorem window_rank_le [Fintype J] (hm : 0 < m) (ℓ : ℕ) (d : ℤ)
    (f : J → P s) (hs : ∀ j, Symmetric (f j)) :
    (windowMatrix m ℓ d f).rank ≤ count s (width m s ℓ) d := by
  apply le_trans _ (sampleMatrix m ℓ d f).rank_le_card_height
  apply rank_ker_le
  intro x hx
  let F := ∑ j, x j • f j
  have hF : Symmetric F := by
    intro σ
    simp only [F, map_sum, map_smul, fun j => hs j σ]
  have ht (i : Rect s (width m s ℓ) d) : sample ((m+1)/2) i F = 0 := by
    have e := congrFun hx i
    simp only [F, map_sum, map_smul, smul_eq_mul]
    simpa only [mulVec, dotProduct, sampleMatrix, of_apply, Pi.zero_apply, mul_comm] using e
  funext i
  have e := window_detection hm F hF ht i
  simp only [F, Finset.mul_sum, mul_smul_comm, coeff_sum, coeff_smul, smul_eq_mul] at e
  simpa only [mulVec, dotProduct, windowMatrix, of_apply, Pi.zero_apply, mul_comm] using e

end FQHEResearch.Laughlin
