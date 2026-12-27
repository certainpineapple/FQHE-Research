import FQHEResearch.JainA04ActualTarget
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators
namespace FQHEResearch.JainA04LiteralMatrices
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainTargetTransferModel

noncomputable def MR : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]

noncomputable def MS (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-5-x,x;-x,x-2]

noncomputable def letterMatrix (x : ℝ) (s : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if s then MS x else MR

def rowVector (z : ℝ×ℝ) : Fin 2 → ℝ := ![z.1,z.2]
noncomputable def endpointColumn (x : ℝ) : Fin 2 → ℝ := ![x,x-2]

/-- Literal matrix multiplication by original MR and MS entries. -/
theorem rsStep_matrix (x : ℝ) (s : Bool) (z : ℝ×ℝ) :
    rowVector (rsRowStep x s z)=Matrix.vecMul (rowVector z) (letterMatrix x s) := by
  funext i
  cases s <;> fin_cases i <;>
    simp [rowVector,rsRowStep,letterMatrix,MR,MS,Matrix.vecMul,Matrix.dotProduct,Fin.sum_univ_two] <;> ring

/-- Actual ordered product of the paper's two explicit matrices. -/
noncomputable def orderedMatrixProduct (x : ℝ) :
    (n : ℕ) → (Fin n→Bool) → Matrix (Fin 2) (Fin 2) ℝ
  | 0,_ => 1
  | n+1,s => letterMatrix x (s 0)*orderedMatrixProduct x n (fun i=>s i.succ)

theorem targetRowProduct_matrix (x : ℝ) (n : ℕ) (s : Fin n→Bool) (z : ℝ×ℝ) :
    rowVector (targetRowProduct x n s z)=Matrix.vecMul (rowVector z) (orderedMatrixProduct x n s) := by
  induction n generalizing z with
  | zero => simp [targetRowProduct,orderedMatrixProduct]
  | succ n ih =>
    rw [targetRowProduct,orderedMatrixProduct,ih,rsStep_matrix]
    funext i
    change (∑ j : Fin 2, (∑ a : Fin 2,rowVector z a * letterMatrix x (s 0) a j) * orderedMatrixProduct x n (fun u=>s u.succ) j i) =
      ∑ a : Fin 2,rowVector z a * (∑ j : Fin 2,letterMatrix x (s 0) a j * orderedMatrixProduct x n (fun u=>s u.succ) j i)
    simp only [Fin.sum_univ_two] <;> ring

/-- Exact scalar X^{-2}u M_{ω1}...M_{ωb} v, in literal
Mathlib two-dimensional matrices and vectors, as printed in A04. -/
theorem targetScalar_literal (x : ℝ) (n : ℕ) (s : Fin n→Bool) :
    ((targetRowProduct x n s (x,2-x)).1*x+
      (targetRowProduct x n s (x,2-x)).2*(x-2))/x^2 =
        Matrix.dotProduct (Matrix.vecMul (rowVector (x,2-x)) (orderedMatrixProduct x n s))
          (endpointColumn x)/x^2 := by
  rw [← targetRowProduct_matrix]
  simp [rowVector,endpointColumn,Matrix.dotProduct,Fin.sum_univ_two]

end FQHEResearch.JainA04LiteralMatrices
