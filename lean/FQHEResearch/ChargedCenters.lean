import FQHEResearch.ChargedResidueOne
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedCenterProduct (S : Finset ℂ) : ℂ[X] :=
  ∏ w ∈ S, (X-C w)

theorem chargedCenterProduct_insert (S : Finset ℂ) (w : ℂ) (hw : w ∉ S) :
    chargedCenterProduct (insert w S) = (X-C w)*chargedCenterProduct S := by
  classical
  simp [chargedCenterProduct, Finset.prod_insert hw]

theorem chargedCenterProduct_eval (S : Finset ℂ) (z : ℂ) :
    (chargedCenterProduct S).eval z = ∏ w ∈ S, (z-w) := by
  classical
  simp [chargedCenterProduct, eval_prod]

theorem chargedCenterProduct_ne_zero (S : Finset ℂ) : chargedCenterProduct S ≠ 0 := by
  classical
  unfold chargedCenterProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro w hw
  exact X_sub_C_ne_zero w

theorem chargedCenterProduct_eval_eq_zero (S : Finset ℂ) (w : ℂ) (hw : w∈S) :
    (chargedCenterProduct S).eval w=0 := by
  classical
  have hS : insert w (S.erase w)=S := Finset.insert_erase hw
  rw [← hS, chargedCenterProduct_insert _ _ (Finset.not_mem_erase _ _)]
  simp

theorem chargedCenterProduct_derivative_ne_zero
    (S : Finset ℂ) (w : ℂ) (hw : w∈S) :
    (chargedCenterProduct S).derivative.eval w≠0 := by
  classical
  have hS : insert w (S.erase w)=S := Finset.insert_erase hw
  rw [←hS, chargedCenterProduct_insert _ _ (Finset.not_mem_erase _ _), derivative_mul]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, eval_add,
    eval_mul, eval_one, one_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  rw [chargedCenterProduct_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hx).1)

theorem chargedResidue_degree_B (F G : ℂ[X]) (r : ℕ)
    (hF : F.natDegree≤r) (hG : G.natDegree≤r) :
    (G-X*F).natDegree≤r+1 := by
  calc
    (G-X*F).natDegree≤max G.natDegree (X*F).natDegree := natDegree_sub_le _ _
    _≤r+1 := max_le (hG.trans (Nat.le_succ _)) (by
      calc
        (X*F).natDegree≤X.natDegree+F.natDegree := natDegree_mul_le
        _≤r+1 := by rw [natDegree_X]; omega)

theorem chargedResidue_one_variable_centers
    (S : Finset ℂ) (F G : ℂ[X]) (κ : ℂ) (r : ℕ)
    (hκ : κ≠0) (hF : F.natDegree≤r) (hG : G.natDegree≤r)
    (hcard : r+2≤S.card)
    (hzero : chargedCenterProduct S*(C κ*F-C (1/2)*(G-X*F).derivative) +
      C (7/2)* (chargedCenterProduct S).derivative*(G-X*F)=0) :
    F=0 ∧ G=0 := by
  apply chargedResidue_one_variable (chargedCenterProduct S) F G S κ (7/2)
    hκ (by norm_num) (chargedCenterProduct_ne_zero S)
    (chargedCenterProduct_eval_eq_zero S)
    (chargedCenterProduct_derivative_ne_zero S)
    _ hzero
  have hd := chargedResidue_degree_B F G r hF hG
  omega

end FQHEResearch
