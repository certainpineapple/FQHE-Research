import FQHEResearch.JainA02OperatorDeterminant

open scoped BigOperators
open Equiv Perm
namespace FQHEResearch.JainA02OperatorDetCommutator
open FQHEResearch.JainA02OperatorDeterminant

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

theorem assignment_update (F : I→I→Op V) (G : I→Op V) (σ : Equiv.Perm I) (a : I) :
    (fun i=>Function.update F a G (σ i) i)=
      Function.update (fun i=>F (σ i) i) (σ.symm a) (G (σ.symm a)) := by
  funext i
  by_cases h : i=σ.symm a
  · subst i
    rw [σ.apply_symm_apply,Function.update_self,Function.update_self]
  · have hn : σ i≠a:=fun he=>h (σ.injective (he.trans (σ.apply_symm_apply a).symm))
    rw [Function.update_noteq hn,Function.update_noteq h]

/-- Exact operator determinant linearity in any row, derived
from the true signed permutation sweep, including all columns. -/
theorem operatorDet_row_linear (F : I→I→Op V) (l : List I) (hl : l.Nodup)
    (hfull : ∀ i : I,i∈l) (r : I) (A B : I→Op V) (a b : ℂ) (v : V) :
    operatorDet (Function.update F r (fun i=>a•A i+b•B i)) l v=
      a•operatorDet (Function.update F r A) l v+b•operatorDet (Function.update F r B) l v := by
  unfold operatorDet signedSweep
  rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [assignment_update,sweep_linear_at _ _ hl _ (hfull _),smul_add,smul_smul]
  congr 1 <;> rw [mul_comm]

theorem sweep_zero_at (F : I→Op V) (l : List I) (i : I) (hi : i∈l) (hz : F i=0) (v : V) :
    sweep F l v=0 := by
  induction l with
  | nil=>simp at hi
  | cons j l ih=>
    by_cases h : j=i
    · subst j
      rw [sweep,hz,LinearMap.zero_apply]
    · have hin : i∈l:=by simpa [Ne.symm h] using hi
      rw [sweep,ih hin,map_zero]

theorem operatorDet_zero_row (F : I→I→Op V) (l : List I) (hfull : ∀ i : I,i∈l)
    (r : I) (v : V) : operatorDet (Function.update F r (fun _=>0)) l v=0 := by
  unfold operatorDet signedSweep
  apply Finset.sum_eq_zero
  intro σ _
  rw [assignment_update]
  rw [sweep_zero_at _ _ (σ.symm r) (hfull _) (Function.update_self _ _ _),smul_zero]

/-- Applying total raising to the determinant equals its
action on the common input plus the sum of determinants with
one row replaced by its true commutator. Changed column
relations are reindexed by each actual permutation, not
identified by an unproved determinant derivative rule. -/
theorem operatorDet_commutator (R : Op V) (F D : I→I→Op V) (l : List I) (hl : l.Nodup)
    (hfull : ∀ i : I,i∈l)
    (h : ∀ a i v,R (F a i v)=F a i (R v)+D a i v) (v : V) :
    R (operatorDet F l v)=operatorDet F l (R v)+
      ∑ a,operatorDet (Function.update F a (D a)) l v := by
  classical
  have hlist : l.toFinset=Finset.univ:=by ext i; simp [hfull]
  unfold operatorDet signedSweep
  rw [map_sum]
  -- Instead regroup the commutator contribution explicitly.
  calc
    _ = ∑ σ : Equiv.Perm I,((((sign σ:ℤ):ℂ))•sweep (fun i=>F (σ i) i) l (R v)+
          ∑ i : I,(((sign σ:ℤ):ℂ))•sweep
            (Function.update (fun j=>F (σ j) j) i (D (σ i) i)) l v) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [map_smul,sweep_commutator R _ _ l hl (fun i f=>h (σ i) i f),hlist,smul_add,Finset.smul_sum]
    _ = (∑ σ : Equiv.Perm I,(((sign σ:ℤ):ℂ))•sweep (fun i=>F (σ i) i) l (R v))+
        ∑ a : I,∑ σ : Equiv.Perm I,(((sign σ:ℤ):ℂ))•sweep
          (fun j=>Function.update F a (D a) (σ j) j) l v := by
      rw [Finset.sum_add_distrib]
      congr 1
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      conv_rhs => rw [← Equiv.sum_comp σ]
      apply Finset.sum_congr rfl
      intro i _
      rw [assignment_update,σ.symm_apply_apply]
    _ = _ := rfl

end FQHEResearch.JainA02OperatorDetCommutator
