import FQHEResearch.ChargedB02PowerPairs

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Once the h derivative rows have been exhausted by h pairs,
contraction with B(w) vanishes identically in w. Hence it also
vanishes with B'(w), removing the c dependence from A. -/
theorem chargedB02PowerA_contract {a q : ℕ} (κ c w : ℂ)
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ) (hB : chargedB02BKernel (q+1) T) :
    chargedContract (fun i=>(chargedPowerBasisA κ c i).eval w) T =
      chargedContract (chargedB02BasisA κ w) T := by
  classical
  funext u
  have hz : (∑ i,chargedPowerBasisB i*C (T (Fin.cons i u)))=0 := by
    apply Polynomial.funext
    intro x
    simp only [eval_finset_sum,eval_mul,eval_C,eval_zero]
    exact congrFun (hB x) u
  have hd := congrArg (fun F : ℂ[X]=>F.derivative.eval w) hz
  simp only [map_sum,derivative_mul,derivative_C,mul_zero,add_zero,eval_finset_sum,
    eval_mul,eval_C,map_zero,eval_zero] at hd
  have ha (i : Fin 2 × Fin a) :
      (chargedPowerBasisA κ c i).eval w =
        chargedB02BasisA κ w i+(1/2-c)*(chargedPowerBasisB i).derivative.eval w := by
    simp only [chargedPowerBasisA,chargedPowerRowA,chargedB02BasisA,chargedPhysicalRowA,
      chargedPowerBasisB,chargedPhysicalRowB,eval_sub,eval_mul,eval_C]
    ring
  simp only [chargedContract,ha,add_mul,Finset.sum_add_distrib]
  simp only [mul_assoc,←Finset.mul_sum,hd,mul_zero,add_zero]

noncomputable def chargedB02PowerAssigned {a n : ℕ} (κ c : ℂ) :
    (q : ℕ)→(Fin q→Fin (n+1))→(Fin q→Fin 2 × Fin a)→
      MvPolynomial (Fin (n+1)) ℂ→MvPolynomial (Fin (n+1)) ℂ
  | 0,_,_,P=>P
  | q+1,L,r,P=>chargedRowAt (L 0) (chargedPowerBasisA κ c (r 0)) (chargedPowerBasisB (r 0))
      (chargedB02PowerAssigned κ c q (Fin.tail L) (Fin.tail r) P)

theorem chargedB02PowerAssigned_list {a n : ℕ} (κ c : ℂ) (q : ℕ)
    (L : Fin q→Fin (n+1)) (r : Fin (n+1)→Fin 2 × Fin a)
    (P : MvPolynomial (Fin (n+1)) ℂ) :
    chargedB02PowerAssigned κ c q L (r ∘ L) P=
      chargedQPSecondRowsApply (chargedPowerBasisA κ c) chargedPowerBasisB
        (fun _=>0) r (List.ofFn L) P := by
  induction q with
  | zero => simp [chargedB02PowerAssigned,chargedQPSecondRowsApply,List.ofFn_zero]
  | succ q ih =>
    rw [List.ofFn_succ]
    simp only [chargedB02PowerAssigned,chargedQPSecondRowsApply,chargedSecondRowAt_zero_C,
      Function.comp_def]
    exact congrArg (chargedRowAt (L 0) (chargedPowerBasisA κ c (r (L 0)))
      (chargedPowerBasisB (r (L 0)))) (ih (Fin.tail L))

theorem chargedB02PowerAssigned_eval {a n : ℕ} (κ c : ℂ) (q : ℕ)
    (L : Fin q→Fin (n+1)) (z : Fin (n+1)→ℂ)
    (T : (Fin q→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hB : chargedB02BKernel q T) (P : MvPolynomial (Fin (n+1)) ℂ) :
    (∑ r,T r*MvPolynomial.eval z (chargedB02PowerAssigned κ c q L r P)) =
      chargedB02CovectorEval (fun i=>chargedB02BasisA κ (z (L i))) T * MvPolynomial.eval z P := by
  classical
  induction q with
  | zero => rw [chargedB02CovectorEval_explicit]; simp [chargedB02PowerAssigned,Finset.sum_mul]
  | succ q ih =>
    let A := fun i : Fin 2 × Fin a=>(chargedPowerBasisA κ c i).eval (z (L 0))
    let B := chargedB02BasisB (a:=a) (z (L 0))
    have hb : chargedContract B T=0 := hB (z (L 0))
    rw [chargedB02Cons_sum q,Finset.sum_comm]
    simp only [chargedB02PowerAssigned,Fin.cons_zero,Fin.tail_cons,chargedRowAt,
      map_add,map_mul,chargedB02Lift_eval]
    have he := chargedB02EliminateHead A B T
      (fun u=>MvPolynomial.eval z (chargedB02PowerAssigned κ c q (Fin.tail L) u P))
      (fun u=>MvPolynomial.eval z (chargedPartial (L 0) (chargedB02PowerAssigned κ c q (Fin.tail L) u P))) hb
    refine he.trans ?_
    rw [ih (Fin.tail L) (chargedContract A T) (chargedTensorAlt_contract T hAlt A)
      (chargedB02BKernel_contract T hAlt hB A),chargedB02CovectorEval_head]
    dsimp only [A]
    rw [chargedB02PowerA_contract κ c _ T hB]
    rfl

theorem chargedB02PowerResidual_eval {a n : ℕ} (κ c : ℂ)
    (z : Fin (n+1)→ℂ) (T : (Fin (n+1)→Fin 2 × Fin a)→ℂ)
    (hAlt : chargedTensorAlt T) (hB : chargedB02BKernel (n+1) T)
    (P : MvPolynomial (Fin (n+1)) ℂ) :
    MvPolynomial.eval z (chargedPowerProjection κ c T P)=
      chargedB02CovectorEval (fun i=>chargedB02BasisA κ (z i)) T*MvPolynomial.eval z P := by
  classical
  unfold chargedPowerProjection chargedQPProjectOnList
  simp only [map_sum,map_mul,MvPolynomial.eval_C]
  have he (r : Fin (n+1)→Fin 2 × Fin a) :
      chargedQPSecondRowsApply (chargedPowerBasisA κ c) chargedPowerBasisB (fun _=>0)
        r (List.finRange (n+1)) P=chargedB02PowerAssigned κ c (n+1) id r P :=
    (chargedB02PowerAssigned_list κ c (n+1) id r P).symm
  simp only [he]
  exact chargedB02PowerAssigned_eval κ c (n+1) id z T hAlt hB P

end FQHEResearch
