import FQHEResearch.ChargedB02QPTrimerExactStep
import FQHEResearch.ChargedPairSumReduction

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedQPPairLowA (A B : ℂ[X]) (w : ℂ) : ℂ :=
  A.eval w+B.derivative.eval w/2

noncomputable def chargedQPPairContraction {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+2)→I)→ℂ) (A B : I→ℂ[X]) (w : ℂ) : (Fin q→I)→ℂ :=
  chargedContract (fun i=>(B i).eval w)
    (chargedContract (fun i=>chargedQPPairLowA (A i) (B i) w) T)

/-- Actual first-order pair contraction on arbitrary row labels, not
restricted to previous f,g basis or only the +d physical shell. -/
theorem chargedQPLowerPair_sum_physical {I : Type*} [Fintype I] {q : ℕ}
    (A B : I→ℂ[X]) (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (u : Fin q→I) (w : ℂ) (H : MvPolynomial (Fin (q+2)) ℂ) :
    (∑ j : I,∑ i : I,MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*
      chargedPairReduction q w
        (chargedRowAt 0 (A i) (B i) (chargedRowAt 1 (A j) (B j)
          ((chargedDifference 0 1)^2*H))))=
      MvPolynomial.C (4*chargedQPPairContraction T A B w u)*chargedPairSpecialize q w H := by
  classical
  let K : I→I→MvPolynomial (Fin q) ℂ := fun i j=>
    chargedPairReduction q w
      (chargedRowAt 0 (A i) (B i) (chargedRowAt 1 (A j) (B j) ((chargedDifference 0 1)^2*H)))
  let f : I→ℂ := fun i=>chargedQPPairLowA (A i) (B i) w
  let g : I→ℂ := fun i=>(B i).eval w
  let S := chargedPairSpecialize q w H
  change (∑ j : I,∑ i : I,MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*K i j)=
    MvPolynomial.C (4*chargedContract g (chargedContract f T) u)*S
  have hd (i j : I) : K i j-K j i=MvPolynomial.C (4*(f i*g j-f j*g i))*S := by
    unfold K
    rw [←map_sub]
    exact chargedQPPair_reduction q w (A i) (B i) (A j) (B j) H
  have h := chargedPairSum_antisym_mv T (chargedTensorAlt_to_head T hAlt) K u
  have hs := congrArg (MvPolynomial.C : ℂ→+*MvPolynomial (Fin q) ℂ)
    (chargedPairTensor_coefficient T (chargedTensorAlt_to_head T hAlt) 1 f g u)
  simp only [mul_one,map_sum,map_mul] at hs
  simp only [hd,←mul_assoc,←Finset.sum_mul] at h
  simp only [map_mul] at h
  rw [hs] at h
  letI : NoZeroDivisors (MvPolynomial (Fin q) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ q
  apply mul_left_cancel₀ (show (2 : MvPolynomial (Fin q) ℂ)≠0 by
    have h2 : (MvPolynomial.C (2:ℂ) : MvPolynomial (Fin q) ℂ)=2 := by simp only [map_ofNat]
    rw [←h2]
    exact MvPolynomial.C_ne_zero.mpr (by norm_num))
  rw [←h]
  simp only [map_mul,map_ofNat]
  ring

theorem chargedQPPairContraction_alt {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedTensorAlt T) (A B : I→ℂ[X]) (w : ℂ) :
    chargedTensorAlt (chargedQPPairContraction T A B w) := by
  unfold chargedQPPairContraction
  exact chargedTensorAlt_contract _ (chargedTensorAlt_contract T hAlt _) _

/-- Once high-count is zero, all high-order C terms can be removed
from the projected tensor itself, not from the physical row space
by an unproved assertion. -/
theorem chargedQPProjectOnList_noHigh {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→ℂ[X]) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (T : (Fin (q+1)→I)→ℂ)
    (hT : ∀ r,chargedQPTupleHighCount high r≠0→T r=0)
    (l : List (Fin (q+1))) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedQPProjectOnList A B C T l H=chargedQPProjectOnList A B (fun _=>0) T l H := by
  classical
  unfold chargedQPProjectOnList
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hz : chargedQPTupleHighCount high r=0
  · have hlow (i : Fin (q+1)) : high (r i)=false := by
      by_contra hne
      have hh : high (r i)=true := by cases e : high (r i) <;> simp_all
      have hle : (if high (r i) then 1 else 0)≤chargedQPTupleHighCount high r := by
        unfold chargedQPTupleHighCount
        exact Finset.single_le_sum (f:=fun i : Fin (q+1)=>if high (r i) then (1:ℕ) else 0)
          (fun i hi=>Nat.zero_le _) (Finset.mem_univ i)
      simp [hh,hz] at hle
    congr 1
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [chargedQPSecondRowsApply,ih,hL (r i) (hlow i)]
  · simp only [hT r hz,map_zero,zero_mul]

end FQHEResearch
