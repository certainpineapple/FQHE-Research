import FQHEResearch.ChargedB02QPAllTrimerGlobalChain

namespace FQHEResearch
open Polynomial Matrix
open scoped BigOperators

private theorem chargedQPCovectorEval_cons {I : Type*} [Fintype I] {q : ℕ}
    (f : I→ℂ) (F : Fin q→I→ℂ) (T : (Fin (q+1)→I)→ℂ) :
    chargedB02CovectorEval (Fin.cons f F) T=
      chargedB02CovectorEval F (chargedContract f T) := by
  rw [chargedB02CovectorEval_head]
  simp only [Fin.cons_zero,Fin.cons_succ]

noncomputable def chargedQPLowerPairCovectors {I : Type*} (A B : I→ℂ[X]) :
    (p : ℕ)→(Fin (p+1)→ℂ)→Fin (2*p+2)→I→ℂ
  | 0,z=>Fin.cons (fun i=>chargedQPPairLowA (A i) (B i) (z 0))
    (Fin.cons (fun i=>(B i).eval (z 0)) Fin.elim0)
  | p+1,z=>Fin.cons (fun i=>chargedQPPairLowA (A i) (B i) (z 0))
    (Fin.cons (fun i=>(B i).eval (z 0)) (chargedQPLowerPairCovectors A B p (Fin.tail z)))

theorem chargedQPLowerPairCovectors_eval {I : Type*} [Fintype I]
    (A B : I→ℂ[X]) (p : ℕ) (z : Fin (p+1)→ℂ) (T : (Fin (2*p+2)→I)→ℂ) :
    chargedB02CovectorEval (chargedQPLowerPairCovectors A B p z) T=
      chargedQPLowerPairChain A B p z T := by
  induction p with
  | zero =>
    simp only [chargedQPLowerPairCovectors,chargedQPCovectorEval_cons,
      chargedQPCovectorEval_empty,chargedQPLowerPairChain,chargedQPPairContraction]
  | succ p ih =>
    simp only [chargedQPLowerPairCovectors,chargedQPCovectorEval_cons]
    change chargedB02CovectorEval (chargedQPLowerPairCovectors A B p (Fin.tail z))
      (chargedQPPairContraction T A B (z 0))=_
    exact ih (Fin.tail z) _

noncomputable def chargedQPTrimerCovectors {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I→ℂ[X]) (high : I→Bool) (n : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→(Fin (n+1)→I→ℂ)→Fin (n+3*h+1)→I→ℂ
  | 0,_,F=>F
  | h+1,z,F=>Fin.cons (chargedQPLowCovector (chargedQPLowLabels I high)
      (fun i=>chargedQPTrimerLowA (A i) (B i) (z 0)))
    (Fin.cons (chargedQPLowCovector (chargedQPLowLabels I high) (fun i=>(B i).eval (z 0)))
      (Fin.cons (chargedQPLowCovector (chargedQPHighLabels I high) (fun i=>(C i).eval (z 0)))
        (chargedQPTrimerCovectors A B C high n h (Fin.tail z) F)))

theorem chargedQPTrimerCovectors_eval {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I→ℂ[X]) (high : I→Bool) (n h : ℕ) (z : Fin h→ℂ)
    (F : Fin (n+1)→I→ℂ) (T : (Fin (n+3*h+1)→I)→ℂ) :
    chargedB02CovectorEval (chargedQPTrimerCovectors A B C high n h z F) T=
      chargedB02CovectorEval F (chargedQPTrimerChain A B C high n h z T) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [chargedQPTrimerCovectors,chargedQPCovectorEval_cons]
    rw [←chargedQPTrimerContraction_mask]
    exact ih (Fin.tail z) _

noncomputable def chargedQPAllTrimerCovectors {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I→ℂ[X]) (high : I→Bool) :
    (h : ℕ)→(Fin (h+1)→ℂ)→Fin (2+3*h+1)→I→ℂ
  | 0,z=>Fin.cons (chargedQPLowCovector (chargedQPLowLabels I high)
      (fun i=>chargedQPTrimerLowA (A i) (B i) (z 0)))
    (Fin.cons (chargedQPLowCovector (chargedQPLowLabels I high) (fun i=>(B i).eval (z 0)))
      (Fin.cons (chargedQPLowCovector (chargedQPHighLabels I high) (fun i=>(C i).eval (z 0))) Fin.elim0))
  | h+1,z=>Fin.cons (chargedQPLowCovector (chargedQPLowLabels I high)
      (fun i=>chargedQPTrimerLowA (A i) (B i) (z 0)))
    (Fin.cons (chargedQPLowCovector (chargedQPLowLabels I high) (fun i=>(B i).eval (z 0)))
      (Fin.cons (chargedQPLowCovector (chargedQPHighLabels I high) (fun i=>(C i).eval (z 0)))
        (chargedQPAllTrimerCovectors A B C high h (Fin.tail z))))

theorem chargedQPAllTrimerCovectors_eval {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I→ℂ[X]) (high : I→Bool) (h : ℕ) (z : Fin (h+1)→ℂ)
    (T : (Fin (2+3*h+1)→I)→ℂ) :
    chargedB02CovectorEval (chargedQPAllTrimerCovectors A B C high h z) T=
      chargedQPAllTrimerChain A B C high h z T := by
  induction h with
  | zero =>
    simp only [chargedQPAllTrimerCovectors,chargedQPCovectorEval_cons,chargedQPCovectorEval_empty]
    rw [←chargedQPTrimerContraction_mask]
    rfl
  | succ h ih =>
    simp only [chargedQPAllTrimerCovectors,chargedQPCovectorEval_cons]
    rw [←chargedQPTrimerContraction_mask]
    exact ih (Fin.tail z) _

/-- Full physical combined group coefficient from the actual occupied
Slater matrix, recovered as one determinant of row covectors. -/
theorem chargedQPTrimerPairChain_det {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I→ℂ[X]) (high : I→Bool) (p h : ℕ) (z : Fin h→ℂ) (v : Fin (p+1)→ℂ)
    (R : Matrix (Fin (2*p+1+3*h+1)) I ℂ) :
    chargedQPLowerPairChain A B p v
      (chargedQPTrimerChain A B C high (2*p+1) h z (chargedQPWedgeTensor R))=
    (R*Matrix.of (fun (r : I) (i : Fin (2*p+1+3*h+1))=>
      chargedQPTrimerCovectors A B C high (2*p+1) h z (chargedQPLowerPairCovectors A B p v) i r)).det := by
  rw [←chargedQPLowerPairCovectors_eval,←chargedQPTrimerCovectors_eval]
  exact chargedQPCovectorEval_wedge R _

theorem chargedQPAllTrimerChain_det {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I→ℂ[X]) (high : I→Bool) (h : ℕ) (z : Fin (h+1)→ℂ)
    (R : Matrix (Fin (2+3*h+1)) I ℂ) :
    chargedQPAllTrimerChain A B C high h z (chargedQPWedgeTensor R)=
      (R*Matrix.of (fun (r : I) (i : Fin (2+3*h+1))=>chargedQPAllTrimerCovectors A B C high h z i r)).det := by
  rw [←chargedQPAllTrimerCovectors_eval]
  exact chargedQPCovectorEval_wedge R _

end FQHEResearch
