import FQHEResearch.ChargedF05Sparse
import FQHEResearch.JainA05PairSum

/-! Single and double pair matrices for one and two pure E rows. -/

open MvPolynomial Matrix
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows JainA05PairJet

variable {n : ℕ}

def singleRows (p : ℕ) (f : Uni) (g : Fin (n+2) → Uni) : Fin (n+3) → Row :=
  Fin.cons (E f) (D p ∘ g)

def doubleRows (p : ℕ) (f h : Uni) (g : Fin (n+3) → Uni) : Fin (n+5) → Row :=
  Fin.cons (E f) (Fin.cons (E h) (D p ∘ g))

def singleMatrix (p : ℕ) (w : ℂ) (r : Fin (n+3) → Row) :
    Matrix (Fin (n+3)) (Fin (n+3)) (V (n+1)) :=
  Matrix.of (fun i => Fin.cons (C (left p w (r i))) (Fin.cons (C (right w (r i)))
    (fun l => chargedLiftRow l (r i).2)))

def doubleMatrix (p : ℕ) (u v : ℂ) (r : Fin (n+5) → Row) :
    Matrix (Fin (n+5)) (Fin (n+5)) (V (n+1)) :=
  Matrix.of (fun i => Fin.cons (C (left p u (r i))) (Fin.cons (C (right u (r i)))
    (Fin.cons (C (left p v (r i))) (Fin.cons (C (right v (r i)))
      (fun l => chargedLiftRow l (r i).2)))))

def matrixOne (w : ℂ) (g : Fin (n+2) → Uni) :
    Matrix (Fin (n+2)) (Fin (n+2)) (V (n+1)) :=
  Matrix.of (fun i => Fin.cons (C ((g i).eval w)) (fun l => chargedLiftRow l (g i)))

def matrixTwo (u v : ℂ) (g : Fin (n+3) → Uni) :
    Matrix (Fin (n+3)) (Fin (n+3)) (V (n+1)) :=
  Matrix.of (fun i => Fin.cons (C ((g i).eval u))
    (Fin.cons (C ((g i).eval v)) (fun l => chargedLiftRow l (g i))))

theorem singleMatrix_det (p : ℕ) (w : ℂ) (f : Uni) (g : Fin (n+2) → Uni) :
    (singleMatrix p w (singleRows p f g)).det = C (f.eval w) * (matrixOne w g).det := by
  rw [sparse _ 0,Fin.val_zero,pow_zero,one_mul]
  · simp only [singleMatrix,of_apply,singleRows,Fin.cons_zero,left_E]
    rfl
  · intro i h
    cases i using Fin.cases with
    | zero => contradiction
    | succ i =>
      cases i using Fin.cases <;>
        simp [singleMatrix,singleRows,right,E,chargedLiftRow]

theorem doubleMatrix_det (p : ℕ) (u v : ℂ) (f h : Uni) (g : Fin (n+3) → Uni) :
    (doubleMatrix p u v (doubleRows p f h g)).det =
      C (f.eval v * h.eval u - f.eval u * h.eval v) * (matrixTwo u v g).det := by
  rw [map_sub,map_mul,map_mul,← blocked_det]
  congr 1
  have hs : Fin.cons (0 : V (n+1)) (fun _ : Fin (n+1) => (0 : V (n+1))) =
      (fun _ : Fin (n+2) => (0 : V (n+1))) := by funext l; cases l using Fin.cases <;> simp
  apply Matrix.ext
  intro i j
  cases i using Fin.cases with
  | zero =>
    simp only [doubleMatrix,blocked,of_apply,doubleRows,Fin.cons_zero,left_E,right_E,map_zero,
      stripe]
    simp [E,chargedLiftRow,Pi.zero_def,hs]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      simp only [doubleMatrix,blocked,of_apply,doubleRows,Fin.cons_succ,Fin.cons_zero,left_E,
        right_E,map_zero,stripe]
      simp [E,chargedLiftRow,Pi.zero_def,hs]
    | succ i =>
      simp only [doubleMatrix,blocked,of_apply,doubleRows,Fin.cons_succ,Function.comp_apply,
        left_D,right_D,map_zero,inset,matrixTwo,Fin.cons_zero]
      rfl

end FQHEResearch.OrbitalWindow.Mark
