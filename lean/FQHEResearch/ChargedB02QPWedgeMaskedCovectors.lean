import FQHEResearch.ChargedB02QPTrimerPairGlobalChain
import FQHEResearch.ChargedB02CovectorEval

namespace FQHEResearch
open Polynomial Matrix Equiv Equiv.Perm
open scoped BigOperators

/-- Generic occupied-row exterior coefficient, allowing three-shell
label space rather than the old two-component product index. -/
noncomputable def chargedQPWedgeTensor {I : Type*} {s : ℕ}
    (A : Matrix (Fin s) I ℂ) (r : Fin s→I) : ℂ :=
  (A.submatrix id r).det

theorem chargedQPWedgeTensor_alt {I : Type*} {s : ℕ}
    (A : Matrix (Fin s) I ℂ) : chargedTensorAlt (chargedQPWedgeTensor A) := by
  classical
  intro r i j hne
  have he : A.submatrix id (r ∘ Equiv.swap i j) =
      (A.submatrix id r).submatrix id (Equiv.swap i j) := rfl
  rw [chargedQPWedgeTensor,chargedQPWedgeTensor,he,Matrix.det_permute',Equiv.Perm.sign_swap hne]
  simp

/-- Exact determinant of all group covectors on a Slater wedge. -/
theorem chargedQPWedgeTensor_det_mul {I : Type*} [Fintype I] {s : ℕ}
    (A : Matrix (Fin s) I ℂ) (B : Matrix I (Fin s) ℂ) :
    (∑ r : Fin s→I,chargedQPWedgeTensor A r*∏ i,B (r i) i)=(A*B).det := by
  classical
  simp only [chargedQPWedgeTensor,Matrix.det_apply,Matrix.mul_apply,
    Matrix.submatrix_apply,id,Units.smul_def,zsmul_eq_mul]
  simp_rw [Fintype.prod_sum]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ hσ
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.prod_mul_distrib]
  ring

theorem chargedQPCovectorEval_wedge {I : Type*} [Fintype I] {s : ℕ}
    (A : Matrix (Fin s) I ℂ) (F : Fin s→I→ℂ) :
    chargedB02CovectorEval F (chargedQPWedgeTensor A)=
      (A*Matrix.of (fun (r : I) (i : Fin s)=>F i r)).det := by
  rw [chargedB02CovectorEval_explicit]
  exact chargedQPWedgeTensor_det_mul A (Matrix.of (fun (r : I) (i : Fin s)=>F i r))

theorem chargedQPCovectorEval_empty {I : Type*} [Fintype I]
    (F : Fin 0→I→ℂ) (T : (Fin 0→I)→ℂ) :
    chargedB02CovectorEval F T=T Fin.elim0 := by
  classical
  rw [chargedB02CovectorEval_explicit]
  have hsingle : (Finset.univ : Finset (Fin 0→I))={Fin.elim0} := by
    ext v
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    funext i
    exact Fin.elim0 i
  rw [hsingle,Finset.sum_singleton]
  simp

noncomputable def chargedQPLowCovector {I : Type*} [DecidableEq I]
    (L : Finset I) (f : I→ℂ) : I→ℂ := fun i=>if i∈L then f i else 0

theorem chargedQPContract_mask {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
    (L : Finset I) (f : I→ℂ) (T : (Fin (q+1)→I)→ℂ) (u : Fin q→I) :
    chargedContract (chargedQPLowCovector L f) T u=
      ∑ i∈L,f i*T (Fin.cons i u) := by
  classical
  unfold chargedContract
  have he : (Finset.univ : Finset I).filter (fun i=>i∈L)=L := by ext i; simp
  rw [←he,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i∈L <;> simp [chargedQPLowCovector,h]

/-- Exact masked low, low, high contraction represented by the
previous general covector evaluation chain. -/
theorem chargedQPTrimerContraction_mask {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
    (L U : Finset I) (T : (Fin (q+3)→I)→ℂ) (A B C : I→ℂ[X]) (w : ℂ) :
    (fun u=>chargedQPTrimerContraction L U T u A B C w)=
      chargedContract (chargedQPLowCovector U (fun i=>(C i).eval w))
        (chargedContract (chargedQPLowCovector L (fun i=>(B i).eval w))
          (chargedContract (chargedQPLowCovector L (fun i=>chargedQPTrimerLowA (A i) (B i) w)) T)) := by
  classical
  funext u
  simp only [chargedQPTrimerContraction,chargedQPContract_mask,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

end FQHEResearch
