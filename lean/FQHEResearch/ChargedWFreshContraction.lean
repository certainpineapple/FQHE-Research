import FQHEResearch.ChargedContractTransform
import FQHEResearch.ChargedJointQuotient

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedCenterProduct_eval_ne_zero_off (S : Finset ℂ) (w : ℂ) (hw : w∉S) :
    (chargedCenterProduct S).eval w≠0 := by
  classical
  rw [chargedCenterProduct_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro z hz
  exact sub_ne_zero.mpr (fun h=>hw (h ▸ hz))

theorem chargedEvalCovector_W_pullback {a d : ℕ} (W : ℂ[X])
    (ha : W.natDegree+d≤a) (b : Fin 2) (w : ℂ)
    (i : Fin 2 × Fin d) :
    (∑ j : Fin 2 × Fin a, (chargedEvalCovector b w j*
        chargedBlockMatrix (chargedMultiplyMatrix W) j i)) =
      W.eval w*chargedEvalCovector b w i := by
  classical
  simp only [chargedEvalCovector,chargedBlockMatrix,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · by_cases hb : b=i.1
    · have hdeg : (W*X^i.2.val).natDegree<a :=
        lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_pow]; have hi := i.2.isLt; omega)
      have he := congrArg (fun p : ℂ[X]=>p.eval w)
        (chargedCoefficientPolynomial_reconstruct (W*X^i.2.val) hdeg)
      simp only [chargedCoefficientPolynomial,eval_finset_sum,eval_mul,eval_C,
        eval_pow,eval_X] at he
      simp only [if_pos rfl,if_pos hb,if_pos hb.symm,if_true,chargedMultiplyMatrix]
      simpa only [mul_comm] using he
    · simp [hb,Ne.symm hb]
  · intro c hc hne
    simp [hne]
  · simp

theorem chargedW_pair_contract_transfer {a d q : ℕ} (W : ℂ[X])
    (hW : W≠0) (hd : 0<d) (ha : W.natDegree+d≤a)
    (Q : (Fin (q+2)→Fin 2 × Fin d)→ℂ) (b c : Fin 2) (w : ℂ)
    (hw : W.eval w≠0)
    (hRaw : chargedContract (chargedEvalCovector (a:=a) b w)
      (chargedContract (chargedEvalCovector (a:=a) c w)
        (chargedTensorTransform (chargedBlockMatrix (chargedMultiplyMatrix W)) (q+2) Q))=0) :
    chargedContract (chargedEvalCovector b w)
      (chargedContract (chargedEvalCovector c w) Q)=0 := by
  classical
  let M : (Fin 2 × Fin a)→(Fin 2 × Fin d)→ℂ :=
    chargedBlockMatrix (chargedMultiplyMatrix W)
  let fb := chargedEvalCovector (a:=d) b w
  let fc := chargedEvalCovector (a:=d) c w
  let z := W.eval w
  have he (u : Fin 2) : (fun j : Fin 2 × Fin d=>
      ∑ i : Fin 2 × Fin a, (chargedEvalCovector u w i*M i j)) =
      fun j=>z*chargedEvalCovector u w j := by
    funext j
    exact chargedEvalCovector_W_pullback W ha u w j
  change chargedContract (chargedEvalCovector (a:=a) b w)
      (chargedContract (chargedEvalCovector (a:=a) c w)
        (chargedTensorTransform M (q+2) Q))=0 at hRaw
  rw [chargedContract_transform M _ (q+1) Q, he c,
      chargedContract_transform M _ q, he b] at hRaw
  obtain ⟨N,hN⟩ := chargedMultiplyMatrix_left_inverse W hW hd ha
  have hM : Function.Injective (chargedMatrixApply M) := by
    intro x y hxy
    have h := congrArg (chargedMatrixApply (chargedBlockMatrix N)) hxy
    change chargedMatrixApply (chargedBlockMatrix N)
      (chargedMatrixApply (chargedBlockMatrix (chargedMultiplyMatrix W)) x) =
      chargedMatrixApply (chargedBlockMatrix N)
        (chargedMatrixApply (chargedBlockMatrix (chargedMultiplyMatrix W)) y) at h
    rw [chargedBlockMatrix_left_inverse _ N hN x,
      chargedBlockMatrix_left_inverse _ N hN y] at h
    exact h
  have hz : chargedContract (fun j=>z*fb j) (chargedContract (fun j=>z*fc j) Q)=0 := by
    apply chargedTensorTransform_injective M hM q
    rw [chargedTensorTransform_zero]
    exact hRaw
  have hc : chargedContract (fun j=>z*fc j) Q = fun v=>z*chargedContract fc Q v := by
    funext v
    exact chargedContract_scale_covector z fc Q v
  funext v
  have h := congrFun hz v
  change chargedContract (fun j=>z*fb j) (chargedContract (fun j=>z*fc j) Q) v=0 at h
  rw [chargedContract_scale_covector,hc,chargedContract_scale_tensor] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hw)).resolve_left hw

/-- Original fresh-center application with actual W product. -/
theorem chargedJointW_fresh_pair_zero {a q : ℕ} (S : Finset ℂ) (ha : S.card<a)
    (Q : (Fin (q+2)→Fin 2 × Fin (a-S.card))→ℂ)
    (b c : Fin 2) (w : ℂ) (hw : w∉S)
    (hRaw : chargedContract (chargedEvalCovector (a:=a) b w)
      (chargedContract (chargedEvalCovector (a:=a) c w)
        (chargedTensorTransform
          (chargedBlockMatrix (chargedMultiplyMatrix (chargedCenterProduct S))) (q+2) Q))=0) :
    chargedContract (chargedEvalCovector b w)
      (chargedContract (chargedEvalCovector c w) Q)=0 := by
  apply chargedW_pair_contract_transfer (chargedCenterProduct S)
    (chargedCenterProduct_ne_zero S) (by omega) _ Q b c w
    (chargedCenterProduct_eval_ne_zero_off S w hw) hRaw
  rw [chargedCenterProduct_natDegree]
  omega

end FQHEResearch
