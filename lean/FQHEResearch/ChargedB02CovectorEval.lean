import FQHEResearch.ChargedPhysicalDeterminant
import FQHEResearch.ChargedComponentRename
import FQHEResearch.ChargedPairReductionCoefficient

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedB02CovectorEval {I : Type*} [Fintype I] {q : ℕ}
    (F : Fin q→I→ℂ) (T : (Fin q→I)→ℂ) : ℂ :=
  chargedTensorTransform F q T id

theorem chargedB02CovectorEval_explicit {I : Type*} [Fintype I] {q : ℕ}
    (F : Fin q→I→ℂ) (T : (Fin q→I)→ℂ) :
    chargedB02CovectorEval F T=∑ r,T r*(∏ i,F i (r i)) := by
  rw [chargedB02CovectorEval,chargedTensorTransform_explicit]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [id]
  ring

theorem chargedB02CovectorEval_head {I : Type*} [Fintype I] {q : ℕ}
    (F : Fin (q+1)→I→ℂ) (T : (Fin (q+1)→I)→ℂ) :
    chargedB02CovectorEval F T =
      chargedB02CovectorEval (fun i=>F i.succ) (chargedContract (F 0) T) := by
  rw [chargedB02CovectorEval,chargedTensorTransform_head_contract]
  rw [chargedB02CovectorEval,chargedTensorTransform_explicit,chargedTensorTransform_explicit]
  apply Finset.sum_congr rfl
  intro r hr
  rfl

theorem chargedB02CovectorEval_wedge {a q : ℕ}
    (A : Matrix (Fin q) (Fin 2 × Fin a) ℂ) (F : Fin q→(Fin 2 × Fin a)→ℂ) :
    chargedB02CovectorEval F (chargedWedgeTensor A)=
      (A * Matrix.of (fun (r : Fin 2 × Fin a) (i : Fin q)=>F i r)).det := by
  rw [chargedB02CovectorEval_explicit]
  exact chargedWedgeTensor_det_mul A (Matrix.of (fun (r : Fin 2 × Fin a) (i : Fin q)=>F i r))

noncomputable def chargedB02BasisA {a : ℕ} (κ w : ℂ) (r : Fin 2 × Fin a) : ℂ :=
    (chargedPhysicalRowA κ (chargedBasisF r) (chargedBasisG r)).eval w

noncomputable def chargedB02BasisB {a : ℕ} (w : ℂ) (r : Fin 2 × Fin a) : ℂ :=
    (chargedPhysicalRowB (chargedBasisF r) (chargedBasisG r)).eval w

theorem chargedB02BasisB_eval {a : ℕ} (w : ℂ) (r : Fin 2 × Fin a) :
    chargedB02BasisB w r=chargedEvalCovector 1 w r-w*chargedEvalCovector 0 w r := by
  simp only [chargedB02BasisB,chargedPhysicalRowB,eval_sub,eval_mul,eval_X,
    chargedBasisF_eval,chargedBasisG_eval]

def chargedB02BKernel {a : ℕ} :
    (q : ℕ)→((Fin q→Fin 2 × Fin a)→ℂ)→Prop
  | 0,_=>True
  | q+1,T=>∀ w,chargedContract (chargedB02BasisB w) T=0

theorem chargedB02BKernel_contract {a q : ℕ}
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hB : chargedB02BKernel (q+1) T) (f : Fin 2 × Fin a→ℂ) :
    chargedB02BKernel q (chargedContract f T) := by
  cases q with
  | zero => trivial
  | succ q =>
    intro w
    exact chargedContract_preserves_kernel T (chargedTensorAlt_to_head T hAlt) _ _ (hB w)

end FQHEResearch
