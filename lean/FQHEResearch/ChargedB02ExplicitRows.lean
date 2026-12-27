import FQHEResearch.ChargedB02ExhaustHighB

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- a=d+1. Actual f,g coordinates of a lowest-shell multiplication
row, scaled by the common nonzero κ (physical A=κX^j, B=0). -/
noncomputable def chargedB02LowRow {d : ℕ} (j : Fin d) :
    Fin 2 × Fin (d+1)→ℂ :=
  fun r=>(if r=(0,j.castSucc) then 1 else 0)+(if r=(1,j.succ) then 1 else 0)

/-- Representative of a high B monomial. Lower-shell corrections do
not change a determinant with the entire lowest shell occupied. -/
noncomputable def chargedB02HighRow {d : ℕ} (k : Fin (d+2)) :
    Fin 2 × Fin (d+1)→ℂ :=
  if hk : k.val<d+1 then
    fun r=>if r=(1,⟨k.val,hk⟩) then 1 else 0
  else fun r=>if r=(0,Fin.last d) then -1 else 0

theorem chargedB02LowRow_covector {d : ℕ} (j : Fin d)
    (f : Fin 2 × Fin (d+1)→ℂ) :
    (∑ r,chargedB02LowRow j r*f r)=f (0,j.castSucc)+f (1,j.succ) := by
  classical
  simp only [chargedB02LowRow,add_mul,Finset.sum_add_distrib]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem chargedB02LowRow_F {d : ℕ} (j : Fin d) (w : ℂ) :
    (∑ r,chargedB02LowRow j r*chargedEvalCovector 0 w r)=w^j.val := by
  rw [chargedB02LowRow_covector]
  simp [chargedEvalCovector]

theorem chargedB02LowRow_B {d : ℕ} (j : Fin d) (w : ℂ) :
    (∑ r,chargedB02LowRow j r*chargedB02BasisB w r)=0 := by
  rw [chargedB02LowRow_covector]
  simp only [chargedB02BasisB_eval,chargedEvalCovector,show (0:Fin 2)≠1 by decide,
    show (1:Fin 2)≠0 by decide,if_pos rfl,if_true,if_false,Fin.coe_castSucc,Fin.val_succ,
    mul_zero,sub_zero,zero_sub,pow_succ]
  ring

theorem chargedB02BasisA_f {d : ℕ} (κ w : ℂ) (j : Fin (d+1)) :
    chargedB02BasisA κ w (0,j)=(κ+((j.val+1:ℕ):ℂ)/2)*w^j.val := by
  have he : chargedPhysicalRowA κ (X^j.val) 0=
      chargedPhysicalRowAction κ (X^j.val) 0 (X^0) := by
    simp [chargedPhysicalRowAction]
  simp only [chargedB02BasisA,chargedBasisF,chargedBasisG,if_pos rfl,if_true]
  rw [he,chargedPhysicalRow_f_monomial,eval_mul,eval_C,eval_pow,eval_X]
  simp

theorem chargedB02BasisA_g_succ {d : ℕ} (κ w : ℂ) (j : Fin d) :
    chargedB02BasisA κ w (1,j.succ)=-((j.val+1:ℕ):ℂ)/2*w^j.val := by
  have he : chargedPhysicalRowA κ 0 (X^j.succ.val)=
      chargedPhysicalRowAction κ 0 (X^j.succ.val) (X^0) := by
    simp [chargedPhysicalRowAction]
  simp only [chargedB02BasisA,chargedBasisF,chargedBasisG,show (1:Fin 2)≠0 by decide,if_false]
  rw [he,chargedPhysicalRow_g_monomial,eval_mul,eval_C,eval_pow,eval_X]
  simp [Fin.val_succ,neg_div] <;> ring

theorem chargedB02LowRow_A {d : ℕ} (κ w : ℂ) (j : Fin d) :
    (∑ r,chargedB02LowRow j r*chargedB02BasisA κ w r)=κ*w^j.val := by
  rw [chargedB02LowRow_covector,chargedB02BasisA_f,chargedB02BasisA_g_succ]
  simp only [Fin.coe_castSucc]
  ring

theorem chargedB02HighRow_B {d : ℕ} (k : Fin (d+2)) (w : ℂ) :
    (∑ r,chargedB02HighRow k r*chargedB02BasisB w r)=w^k.val := by
  classical
  unfold chargedB02HighRow
  by_cases hk : k.val<d+1
  · simp only [dif_pos hk,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp [chargedB02BasisB_eval,chargedEvalCovector]
  · simp only [dif_neg hk,ite_mul,neg_one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have hval : k.val=d+1 := by omega
    simp [chargedB02BasisB_eval,chargedEvalCovector,hval,pow_succ]
    ring

end FQHEResearch
