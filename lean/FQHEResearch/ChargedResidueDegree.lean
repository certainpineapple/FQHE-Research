import FQHEResearch.ChargedResidueHeadMaps
import FQHEResearch.ChargedResidueInterpolation
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.MvPolynomial.Degrees

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedFinSuccEquiv_C {n : ℕ} (c : ℂ) :
    MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.C c)=Polynomial.C (MvPolynomial.C c) := by
  first
  | exact (MvPolynomial.finSuccEquiv ℂ n).commutes c
  | simpa [MvPolynomial.algebraMap_eq,Polynomial.algebraMap_eq] using (MvPolynomial.finSuccEquiv ℂ n).commutes c
  | exact DFunLike.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R:=ℂ) (n:=n)) c

theorem chargedResidueHeadSpecialize_eval_split (n : ℕ) (w : ℂ)
    (p : MvPolynomial (Fin (n+1)) ℂ) :
    chargedResidueHeadSpecialize n w p=
      (MvPolynomial.finSuccEquiv ℂ n p).eval (MvPolynomial.C w) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [chargedFinSuccEquiv_C,chargedResidueHeadSpecialize_C]; simp
  | add p r hp hr => simp only [map_add,Polynomial.eval_add,hp,hr]
  | mul_X p i hp =>
    refine Fin.cases ?_ ?_ i
    · simp [chargedResidueHeadSpecialize_X_zero,MvPolynomial.finSuccEquiv_X_zero,hp]
    · intro j
      simp [chargedResidueHeadSpecialize_X_succ,MvPolynomial.finSuccEquiv_X_succ,hp]

theorem chargedDegreeOf_sum_bound {I : Type*} {n : ℕ}
    (i : Fin n) (r : ℕ) (S : Finset I) (p : I→MvPolynomial (Fin n) ℂ)
    (h : ∀ j∈S, MvPolynomial.degreeOf i (p j)≤r) :
    MvPolynomial.degreeOf i (∑ j∈S,p j)≤r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans
      (max_le (h j (Finset.mem_insert_self _ _)) (ih (fun k hk=>h k (Finset.mem_insert_of_mem hk))))

theorem chargedResidueHeadSpecialize_degree {n : ℕ} (w : ℂ) (p : MvPolynomial (Fin (n+1)) ℂ)
    (i : Fin n) (r : ℕ) (h : MvPolynomial.degreeOf i.succ p≤r) :
    MvPolynomial.degreeOf i (chargedResidueHeadSpecialize n w p)≤r := by
  classical
  rw [chargedResidueHeadSpecialize_eval_split,Polynomial.eval_eq_sum_range]
  apply chargedDegreeOf_sum_bound
  intro k hk
  calc
    _≤MvPolynomial.degreeOf i ((MvPolynomial.finSuccEquiv ℂ n p).coeff k) := by
      rw [←map_pow]
      exact MvPolynomial.degreeOf_mul_C_le _ _ _
    _≤MvPolynomial.degreeOf i.succ p := MvPolynomial.degreeOf_coeff_finSuccEquiv _ _ _
    _≤r := h

def chargedResidueBound {n : ℕ} (r : ℕ)
    (R : (Fin n→Fin 2)→MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ ε i, MvPolynomial.degreeOf i (R ε)≤r

theorem chargedResidueHeadF_bound {n : ℕ} (r : ℕ)
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (h : chargedResidueBound r R) (w : ℂ) :
    chargedResidueBound r (chargedResidueHeadF R w) := by
  intro ε i
  exact chargedResidueHeadSpecialize_degree w _ i r (h _ i.succ)

theorem chargedResidueHeadB_bound {n : ℕ} (r : ℕ)
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (h : chargedResidueBound r R) (w : ℂ) :
    chargedResidueBound r (chargedResidueHeadB R w) := by
  intro ε i
  unfold chargedResidueHeadB chargedResidueHeadF
  rw [sub_eq_add_neg,show -(MvPolynomial.C w*chargedResidueHeadSpecialize n w (R (Fin.cons 0 ε)))=
    MvPolynomial.C (-w)*chargedResidueHeadSpecialize n w (R (Fin.cons 0 ε)) by rw [map_neg,neg_mul]]
  apply (MvPolynomial.degreeOf_add_le _ _ _).trans
  apply max_le
  · exact chargedResidueHeadSpecialize_degree w _ i r (h _ i.succ)
  · exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
      (chargedResidueHeadSpecialize_degree w _ i r (h _ i.succ))

theorem chargedResidue_headB_degree {n : ℕ} (r : ℕ)
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ) (h : chargedResidueBound r R)
    (ε : Fin n→Fin 2) :
    (MvPolynomial.finSuccEquiv ℂ n (R (Fin.cons 1 ε)) -
      X*MvPolynomial.finSuccEquiv ℂ n (R (Fin.cons 0 ε))).natDegree≤r+1 := by
  have hF : (MvPolynomial.finSuccEquiv ℂ n (R (Fin.cons 0 ε))).natDegree≤r := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact h _ 0
  have hG : (MvPolynomial.finSuccEquiv ℂ n (R (Fin.cons 1 ε))).natDegree≤r := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact h _ 0
  -- General coefficient ring version of earlier degree_B.
  apply le_trans (natDegree_sub_le _ _)
  apply max_le (hG.trans (Nat.le_succ _))
  apply le_trans natDegree_mul_le
  rw [natDegree_X]
  omega

end FQHEResearch
