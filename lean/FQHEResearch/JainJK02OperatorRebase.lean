import FQHEResearch.JainA02OperatorDetCommutator

open scoped BigOperators
open Equiv Perm
namespace FQHEResearch.JainJK02OperatorRebase
open JainA02OperatorDeterminant JainA02OperatorDetCommutator

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

/-- A swap of two actual operator rows reverses the determinant,
even if the endomorphisms on one column need not commute. -/
theorem operatorDet_swap (F : I→I→Op V) (l : List I) (v : V)
    (r s : I) (hne : r≠s) :
    operatorDet (F∘Equiv.swap r s) l v= -operatorDet F l v := by
  classical
  let e : Equiv.Perm I≃Equiv.Perm I := Equiv.mulLeft (Equiv.swap r s)
  have he (σ : Equiv.Perm I) :
      signedSweep (F∘Equiv.swap r s) l σ v= -signedSweep F l (e σ) v := by
    unfold signedSweep
    change (((sign σ:ℤ):ℂ))•sweep (fun i=>F ((Equiv.swap r s) (σ i)) i) l v=_
    change _= -((((sign ((Equiv.swap r s)*σ):ℤ):ℂ))•
      sweep (fun i=>F ((Equiv.swap r s) (σ i)) i) l v)
    rw [map_mul,Equiv.Perm.sign_swap hne]
    push_cast
    simp
  unfold operatorDet
  simp_rw [he]
  rw [Finset.sum_neg_distrib]
  exact congrArg Neg.neg (e.sum_comp (fun σ=>signedSweep F l σ v))

/-- Scaling a single actual operator row scales its determinant.
This is a corollary of the already verified multilinear sweep. -/
theorem operatorDet_row_scale (F : I→I→Op V) (l : List I) (hl : l.Nodup)
    (hfull : ∀ i:I,i∈l) (r : I) (a : ℂ) (v : V) :
    operatorDet (Function.update F r (fun i=>a•F r i)) l v=a•operatorDet F l v := by
  have h := operatorDet_row_linear F l hl hfull r (F r) (fun _=>0) a 0 v
  simpa only [zero_smul,add_zero,Function.update_eq_self] using h

/-- In the operator determinant, replacing one row by a multiple
of another row gives zero, by the existing alternating theorem. -/
theorem operatorDet_copy_row_zero (F : I→I→Op V) (l : List I) (v : V)
    (r s : I) (hne : r≠s) :
    operatorDet (Function.update F r (F s)) l v=0 := by
  apply duplicate_rows_zero _ _ _ r s hne
  rw [Function.update_self,Function.update_of_ne hne.symm]

/-- Generic row addition, using the *actual* operator sweep and
exact row-change coefficients. -/
theorem operatorDet_add_row (F : I→I→Op V) (l : List I) (hl : l.Nodup)
    (hfull : ∀ i:I,i∈l) (r s : I) (hne : r≠s) (a b : ℂ) (v : V) :
    operatorDet (Function.update F r (fun i=>a•F r i+b•F s i)) l v=a•operatorDet F l v := by
  rw [operatorDet_row_linear F l hl hfull r (F r) (F s) a b v,
    Function.update_eq_self,operatorDet_copy_row_zero F l v r s hne,smul_zero,add_zero]

end FQHEResearch.JainJK02OperatorRebase
