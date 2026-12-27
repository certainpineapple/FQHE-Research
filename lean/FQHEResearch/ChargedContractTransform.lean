import FQHEResearch.ChargedTensorTransform
import FQHEResearch.ChargedExteriorContract
import FQHEResearch.ChargedBlockMatrix

namespace FQHEResearch
open scoped BigOperators

theorem chargedContract_transform {I J : Type*} [Fintype I] [Fintype J]
    (M : I→J→ℂ) (f : I→ℂ) (q : ℕ)
    (T : (Fin (q+1)→J)→ℂ) :
    chargedContract f (chargedTensorTransform M (q+1) T) =
      chargedTensorTransform M q (chargedContract (fun j=>∑ i, (f i*M i j)) T) := by
  classical
  funext u
  change (∑ i : I, (f i*(∑ j : J, (M i j*chargedTensorTransform M q
    (fun v=>T (Fin.cons j v)) u)))) =
    chargedTensorTransform M q
      (fun v=>∑ j : J, ((∑ i : I,(f i*M i j))*T (Fin.cons j v))) u
  rw [chargedTensorTransform_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem chargedTensorTransform_zero {I J : Type*} [Fintype J]
    (M : I→J→ℂ) (q : ℕ) :
    chargedTensorTransform M q (0 : (Fin q→J)→ℂ)=0 := by
  classical
  induction q with
  | zero => rfl
  | succ q ih =>
    funext u
    simp only [chargedTensorTransform, Pi.zero_apply]
    have he : chargedTensorTransform M q (fun _ : Fin q→J=>0)=0 := ih
    simp [he]

theorem chargedTensorTransform_injective {I J : Type*} [Fintype J]
    (M : I→J→ℂ) (hM : Function.Injective (chargedMatrixApply M)) (q : ℕ) :
    Function.Injective (chargedTensorTransform M q) := by
  classical
  induction q with
  | zero =>
    intro T U h
    funext v
    have he : v=Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [he]
    exact congrFun h Fin.elim0
  | succ q ih =>
    intro T U h
    have hslice (j : J) : (fun v=>T (Fin.cons j v)) = fun v=>U (Fin.cons j v) := by
      apply ih
      funext u
      have hv : chargedMatrixApply M
          (fun j=>chargedTensorTransform M q (fun v=>T (Fin.cons j v)) u) =
        chargedMatrixApply M
          (fun j=>chargedTensorTransform M q (fun v=>U (Fin.cons j v)) u) := by
        funext i
        have he := congrFun h (Fin.cons i u)
        simpa only [chargedTensorTransform,Fin.cons_zero,Fin.tail_cons,chargedMatrixApply] using he
      exact congrFun (hM hv) j
    funext v
    simpa only [Fin.cons_self_tail] using congrFun (hslice (v 0)) (Fin.tail v)

theorem chargedContract_scale_covector {I : Type*} [Fintype I] {q : ℕ}
    (c : ℂ) (f : I→ℂ) (T : (Fin (q+1)→I)→ℂ) (u : Fin q→I) :
    chargedContract (fun i=>c*f i) T u=c*chargedContract f T u := by
  classical
  simp only [chargedContract,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem chargedContract_scale_tensor {I : Type*} [Fintype I] {q : ℕ}
    (c : ℂ) (f : I→ℂ) (T : (Fin (q+1)→I)→ℂ) (u : Fin q→I) :
    chargedContract f (fun v=>c*T v) u=c*chargedContract f T u := by
  classical
  simp only [chargedContract,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end FQHEResearch
