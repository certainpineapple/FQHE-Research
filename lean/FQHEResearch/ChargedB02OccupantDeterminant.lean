import FQHEResearch.ChargedB02OccupantMatrix
import FQHEResearch.ChargedB02ResidualProjection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace FQHEResearch
open Matrix
open scoped BigOperators

noncomputable def chargedB02LowNumeric (κ : ℂ) (n h : ℕ) (z : Fin h→ℂ) (Z : Fin (n+1)→ℂ) :
    Matrix (Fin (n+h+1)) (Fin (n+h+1)) ℂ :=
  fun i j=>chargedB02LeftWeight κ n h j*(chargedB02AllCenters n h z Z j)^i.val

noncomputable def chargedB02HighNumeric {n h : ℕ} (z : Fin h→ℂ) (r : Fin h→Fin (n+h+3)) :
    Matrix (Fin h) (Fin h) ℂ :=
  fun i j=>(z j)^(r i).val

theorem chargedB02LowNumeric_det (κ : ℂ) (n h : ℕ) (z : Fin h→ℂ) (Z : Fin (n+1)→ℂ) :
    (chargedB02LowNumeric κ n h z Z).det =
      (∏ j,chargedB02LeftWeight κ n h j)*
      (Matrix.vandermonde (chargedB02AllCenters n h z Z)).det := by
  classical
  have he : chargedB02LowNumeric κ n h z Z=
      (Matrix.vandermonde (chargedB02AllCenters n h z Z)).transpose*
        Matrix.diagonal (chargedB02LeftWeight κ n h) := by
    ext i j
    simp [chargedB02LowNumeric,Matrix.mul_diagonal,Matrix.vandermonde_apply,Matrix.transpose_apply,mul_comm]
  rw [he,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,mul_comm]

/-- Exact numeric determinant after actual pair covectors and residual
physical A evaluation columns. The original first-shell determinant is
the Vandermonde of ALL group centers, not just paired centers. -/
theorem chargedB02Occupant_covector_det (κ : ℂ) (n h : ℕ)
    (z : Fin h→ℂ) (Z : Fin (n+1)→ℂ) (r : Fin h→Fin (n+h+3)) :
    chargedB02CovectorEval
      (chargedB02Interleave n h z (fun i=>chargedB02BasisA κ (Z i)))
      (chargedWedgeTensor (chargedB02OccupantMatrix n h r)) =
      (∏ j,chargedB02LeftWeight κ n h j)*
      (Matrix.vandermonde (chargedB02AllCenters n h z Z)).det*
      (chargedB02HighNumeric z r).det := by
  classical
  let e := chargedB02ColumnEquiv n h
  let F := chargedB02Interleave (a:=n+h+2) n h z (fun i=>chargedB02BasisA κ (Z i))
  let M := chargedB02OccupantMatrix n h r * Matrix.of (fun (t : Fin 2 × Fin (n+h+2)) (j : Fin (chargedB02RemainingCount n h+1))=>F j t)
  let L := chargedB02LowNumeric κ n h z Z
  let B := chargedB02HighNumeric z r
  let C : Matrix (Fin h) (Fin (n+h+1)) ℂ :=
    fun i j=>∑ t,chargedB02HighRow (r i) t*
      chargedB02LeftCov n h z (fun k=>chargedB02BasisA κ (Z k)) j t
  have hr (i : Fin (n+h+1) ⊕ Fin h) :
      chargedB02ColumnCode n h (e.symm i)=i := e.apply_symm_apply i
  have hl (j : Fin (n+h+1)) :
      F (e.symm (Sum.inl j))=chargedB02LeftCov n h z (fun i=>chargedB02BasisA κ (Z i)) j :=
    chargedB02Column_left n h z _ j
  have hb (j : Fin h) : F (e.symm (Sum.inr j))=chargedB02BasisB (z j) :=
    chargedB02Column_right n h z _ j
  have he : M.submatrix e.symm e.symm=Matrix.fromBlocks L 0 C B := by
    ext i j
    change (∑ t,chargedB02OccupantMatrix n h r (e.symm i) t*F (e.symm j) t)=_
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [chargedB02OccupantMatrix,hr,hl,Matrix.fromBlocks_apply₁₁,L,chargedB02LowNumeric]
        exact chargedB02LowLeft_eval κ n h z Z i j
      | inr j =>
        simp only [chargedB02OccupantMatrix,hr,hb,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply]
        exact chargedB02LowRow_B i (z j)
    | inr i =>
      cases j with
      | inl j =>
        simp only [chargedB02OccupantMatrix,hr,hl,Matrix.fromBlocks_apply₂₁,C]
      | inr j =>
        simp only [chargedB02OccupantMatrix,hr,hb,Matrix.fromBlocks_apply₂₂,B,chargedB02HighNumeric]
        exact chargedB02HighRow_B (r i) (z j)
  rw [chargedB02CovectorEval_wedge]
  change M.det=_
  calc
    _ = (M.submatrix e.symm e.symm).det := (Matrix.det_submatrix_equiv_self e.symm M).symm
    _ = L.det*B.det := by rw [he,Matrix.det_fromBlocks_zero₁₂]
    _ = _ := by rw [chargedB02LowNumeric_det]

end FQHEResearch
