import FQHEResearch.ChargedB02CovectorEval
import FQHEResearch.ChargedOrderedRows
import FQHEResearch.ChargedWClearedRow
import Mathlib.Data.List.OfFn

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedB02AssignedRows {a n : ℕ} (κ : ℂ) :
    (q : ℕ)→(Fin q→Fin (n+1))→(Fin q→Fin 2 × Fin a)→
      MvPolynomial (Fin (n+1)) ℂ→MvPolynomial (Fin (n+1)) ℂ
  | 0,_,_,P=>P
  | q+1,L,r,P=>chargedBasisRowAt κ (L 0) (r 0)
      (chargedB02AssignedRows κ q (Fin.tail L) (Fin.tail r) P)

theorem chargedB02AssignedRows_list {a n : ℕ} (κ : ℂ) (q : ℕ)
    (L : Fin q→Fin (n+1)) (r : Fin (n+1)→Fin 2 × Fin a)
    (P : MvPolynomial (Fin (n+1)) ℂ) :
    chargedB02AssignedRows κ q L (r ∘ L) P=
      chargedRowsApply κ r (List.ofFn L) P := by
  induction q with
  | zero => simp [chargedB02AssignedRows,chargedRowsApply,List.ofFn_zero]
  | succ q ih =>
    rw [List.ofFn_succ]
    simp only [chargedB02AssignedRows,chargedRowsApply,Function.comp_def]
    exact congrArg (chargedBasisRowAt κ (L 0) (r (L 0))) (ih (Fin.tail L))

theorem chargedB02Cons_sum {I R : Type*} [Fintype I] [AddCommMonoid R] (q : ℕ)
    (F : (Fin (q+1)→I)→R) :
    (∑ r,F r)=∑ i : I,∑ u : Fin q→I,F (Fin.cons i u) := by
  classical
  calc
    _ = ∑ x : I×(Fin q→I),F (chargedConsEquiv I q x) := by
      symm
      exact Fintype.sum_equiv (chargedConsEquiv I q) _ _ (fun x=>rfl)
    _ = _ := by rw [Fintype.sum_prod_type (fun x=>F (chargedConsEquiv I q x))]; rfl

theorem chargedB02Lift_eval {n : ℕ} (i : Fin (n+1)) (z : Fin (n+1)→ℂ) (p : ℂ[X]) :
    MvPolynomial.eval z (chargedLiftRow i p)=p.eval (z i) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [chargedLiftRow_add,map_add,eval_add,hp,hr]
  | monomial k c => simp [chargedLiftRow,Polynomial.eval₂_monomial,Polynomial.eval_monomial]

theorem chargedB02BasisRow_eval {a n : ℕ} (κ : ℂ) (i : Fin (n+1))
    (r : Fin 2 × Fin a) (z : Fin (n+1)→ℂ) (P : MvPolynomial (Fin (n+1)) ℂ) :
    MvPolynomial.eval z (chargedBasisRowAt κ i r P)=
      chargedB02BasisA κ (z i) r*MvPolynomial.eval z P+
      chargedB02BasisB (z i) r*MvPolynomial.eval z (chargedPartial i P) := by
  simp only [chargedBasisRowAt,chargedRowAt,map_add,map_mul,chargedB02Lift_eval,
    chargedB02BasisA,chargedB02BasisB]

theorem chargedB02EliminateHead {I : Type*} [Fintype I] {q : ℕ}
    (A B : I→ℂ) (T : (Fin (q+1)→I)→ℂ)
    (P D : (Fin q→I)→ℂ) (hB : chargedContract B T=0) :
    (∑ u : Fin q→I,∑ i : I,T (Fin.cons i u)*(A i*P u+B i*D u))=
      ∑ u : Fin q→I,chargedContract A T u*P u := by
  classical
  apply Finset.sum_congr rfl
  intro u hu
  have hb : chargedContract B T u=0 := congrFun hB u
  calc
    _ = (∑ i,A i*T (Fin.cons i u))*P u+(∑ i,B i*T (Fin.cons i u))*D u := by
      rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      change chargedContract A T u*P u+chargedContract B T u*D u=_
      rw [hb,zero_mul,add_zero]

/-- Actual residual projection when all remaining B covectors vanish.
No derivative term is neglected: the B term vanishes after summing
the head basis assignment; then use the actual preserved common kernel. -/
theorem chargedB02AssignedRows_BKernel_eval {a n : ℕ} (κ : ℂ) (q : ℕ)
    (L : Fin q→Fin (n+1)) (z : Fin (n+1)→ℂ)
    (T : (Fin q→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hB : chargedB02BKernel q T) (P : MvPolynomial (Fin (n+1)) ℂ) :
    (∑ r,T r*MvPolynomial.eval z (chargedB02AssignedRows κ q L r P)) =
      chargedB02CovectorEval (fun i=>chargedB02BasisA κ (z (L i))) T * MvPolynomial.eval z P := by
  classical
  induction q with
  | zero => rw [chargedB02CovectorEval_explicit]; simp [chargedB02AssignedRows,Finset.sum_mul]
  | succ q ih =>
    let A := chargedB02BasisA (a:=a) κ (z (L 0))
    let B := chargedB02BasisB (a:=a) (z (L 0))
    have hb : chargedContract B T=0 := hB (z (L 0))
    rw [chargedB02Cons_sum q,Finset.sum_comm]
    simp only [chargedB02AssignedRows,Fin.cons_zero,Fin.tail_cons,chargedB02BasisRow_eval]
    rw [chargedB02EliminateHead A B T
      (fun u=>MvPolynomial.eval z (chargedB02AssignedRows κ q (Fin.tail L) u P))
      (fun u=>MvPolynomial.eval z (chargedPartial (L 0) (chargedB02AssignedRows κ q (Fin.tail L) u P))) hb]
    rw [ih (Fin.tail L) (chargedContract A T) (chargedTensorAlt_contract T hAlt A)
      (chargedB02BKernel_contract T hAlt hB A)]
    rw [chargedB02CovectorEval_head]
    rfl

theorem chargedB02ResidualProjection_eval {a n : ℕ} (κ : ℂ)
    (z : Fin (n+1)→ℂ) (T : (Fin (n+1)→Fin 2 × Fin a)→ℂ)
    (hAlt : chargedTensorAlt T) (hB : chargedB02BKernel (n+1) T)
    (P : MvPolynomial (Fin (n+1)) ℂ) :
    MvPolynomial.eval z (chargedProjectionLinear κ T P)=
      chargedB02CovectorEval (fun i=>chargedB02BasisA κ (z i)) T*MvPolynomial.eval z P := by
  classical
  rw [chargedProjectionLinear_eq_ordered_rows κ T (List.finRange (n+1))
    (List.nodup_finRange _) (by intro i; simp)]
  simp only [map_sum,map_mul,MvPolynomial.eval_C]
  have he (r : Fin (n+1)→Fin 2 × Fin a) :
      chargedRowsApply κ r (List.finRange (n+1)) P=
        chargedB02AssignedRows κ (n+1) id r P := by
    exact (chargedB02AssignedRows_list κ (n+1) id r P).symm
  simp only [he]
  exact chargedB02AssignedRows_BKernel_eval κ (n+1) id z T hAlt hB P

end FQHEResearch
