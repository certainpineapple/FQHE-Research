import FQHEResearch.ChargedB02PowerQPNonzero

namespace FQHEResearch.PowerQP
open Polynomial

noncomputable def mixedFactor (s : ℕ) (k h : ℕ) (P : ℂ)
    (z : Fin h→ℂ) (v : Fin (k+1)→ℂ) : ℂ :=
  trimerScalar s h z 1*pairScalar s k v (trimerWeight s h z 1)*
    ((h:ℂ)*(beta s:ℂ)+((k+1:ℕ):ℂ)*(gamma s:ℂ)-P)*
    (Matrix.vandermonde (chargedQPGroupCenters (k+1) h z v)).det^2

noncomputable def mixedDecoder (s : ℕ) (k h a : ℕ) (P : ℂ) :
    MvPolynomial (Fin (2*k+1+3*h+1)) ℂ→ₗ[ℂ](chargedB02HighIndex (0+h) a→ℂ) :=
  let v := chargedB02Extra a (k+1)
  let trim := fun Z : Fin (0+h)→ℂ=>fun i : Fin h=>Z (Fin.cast (Nat.zero_add h).symm i)
  chargedB02GridRecover a
    (fun Z=>(chargedB02Eval (Fin.elim0 : Fin 0→ℂ)).comp
      ((pairs s k v).comp (trimers s (2*k+1) h (trim Z))))
    (fun Z=>mixedFactor s k h P (trim Z) v)

theorem mixed_decoder_apply (s : ℕ) (hs : 1 ≤ s) (k h a : ℕ) (P : ℂ)
    (hP : (h:ℂ)*(beta s:ℂ)+((k+1:ℕ):ℂ)*(gamma s:ℂ)≠P)
    (Ahi Bhi : Fin a→ℂ[X]) (F : chargedB02HighIndex (0+h) a→ℂ) :
    mixedDecoder s k h a P
      (mixedProjection s k h a P Ahi Bhi F)=F := by
  classical
  unfold mixedDecoder
  dsimp only
  apply chargedB02GridRecover_eq
  intro t ht
  let Z := chargedB02Nodes a ∘ t
  let v := chargedB02Extra a (k+1)
  let z : Fin h→ℂ := fun i=>Z (Fin.cast (Nat.zero_add h).symm i)
  have hZ : Function.Injective Z := (chargedB02Nodes_injective a).comp ht
  have hz : Function.Injective z := by
    intro i j hh
    have e := congrArg (fun i : Fin (0+h)=>i.val) (hZ hh)
    exact Fin.ext e
  have hZeq : chargedQPGroupCenters 0 h z (Fin.elim0 : Fin 0→ℂ)=Z := by
    funext i
    rw [chargedQPGroupCenters_empty]
    dsimp only [z]
    congr 1
  have hc : ∀ i j,z i≠v j := fun i j=>
    chargedB02Nodes_ne_extra a (k+1) (t (Fin.cast (Nat.zero_add h).symm i)) j
  let w := chargedQPGroupCenters (k+1) h z v
  let β := groupWeights s (k+1) h (fun _=>gamma s)
  have hw : Function.Injective w := chargedQPGroupCenters_injective (k+1) h z v hz
    (chargedB02Extra_injective _ _) hc
  let b := chargedQPWeightAt w β
  have hb (j : Fin (k+1+h)) : b (w j)=β j := chargedQPWeightAt_eval w β hw j
  have hsum : (∑ x∈Finset.univ.image w,(b x:ℂ))=(h:ℂ)*(beta s:ℂ)+((k+1:ℕ):ℂ)*(gamma s:ℂ) := by
    rw [chargedQPWeightAt_sum w β hw]
    dsimp only [β]
    rw [groupWeights_sum]
    simp only [Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hprod : trimerScalar s h z 1*
      pairScalar s k v (trimerWeight s h z 1)*
        (Matrix.vandermonde w).det^2≠0 := by
    exact mul_ne_zero (mul_ne_zero (trimerScalar_ne s h z hz 1 (by simp))
      (pairScalar_ne s hs k v (chargedB02Extra_injective a _) _
        (fun j=>trimerWeight_ne s h z (v j) (fun i=>hc i j) 1 (by simp))))
      (pow_ne_zero _ (chargedB02Vandermonde_numeric_nonzero w hw))
  constructor
  · change mixedFactor s k h P z v≠0
    unfold mixedFactor
    rw [mul_right_comm]
    exact mul_ne_zero hprod (sub_ne_zero.mpr hP)
  · have he := mixed_readout s hs k h a P Ahi Bhi F z v hw b hb
    dsimp only [w] at hsum
    rw [hZeq,hsum] at he
    change MvPolynomial.eval (Fin.elim0 : Fin 0→ℂ)
      (pairs s k v (trimers s (2*k+1) h z
        (mixedProjection s k h a P Ahi Bhi F)))=
      mixedFactor s k h P z v * MvPolynomial.eval Z (chargedB02HighCombination F)
    rw [he,MvPolynomial.eval_C]
    rfl

noncomputable def allDecoder (s : ℕ) (h a : ℕ) (P : ℂ) :
    MvPolynomial (Fin (2+3*h+1)) ℂ→ₗ[ℂ](chargedB02HighIndex (1+h) a→ℂ) :=
  let trim := fun Z : Fin (1+h)→ℂ=>fun i : Fin (h+1)=>Z (Fin.cast (by omega : h+1=1+h) i)
  chargedB02GridRecover a
    (fun Z=>(chargedB02Eval (Fin.elim0 : Fin 0→ℂ)).comp (allTrimers s h (trim Z)))
    (fun Z=>trimerScalar s (h+1) (trim Z) 1*
      (((h+1:ℕ):ℂ)*(beta s:ℂ)-P)*(Matrix.vandermonde Z).det^2)

theorem all_decoder_apply (s : ℕ) (hs : 1 ≤ s) (h a : ℕ) (P : ℂ)
    (hP : ((h+1:ℕ):ℂ)*(beta s:ℂ)≠P)
    (Ahi Bhi : Fin a→ℂ[X]) (F : chargedB02HighIndex (1+h) a→ℂ) :
    allDecoder s h a P (allProjection s h a P Ahi Bhi F)=F := by
  classical
  unfold allDecoder
  dsimp only
  apply chargedB02GridRecover_eq
  intro t ht
  let Z := chargedB02Nodes a ∘ t
  have hZ : Function.Injective Z := (chargedB02Nodes_injective a).comp ht
  let z : Fin (h+1)→ℂ := fun i=>Z (Fin.cast (by omega : h+1=1+h) i)
  have hz : Function.Injective z := by
    intro i j hh
    have e := congrArg (fun i : Fin (1+h)=>i.val) (hZ hh)
    exact Fin.ext e
  let w := chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))
  have hwZ : w=Z := by
    funext i
    dsimp only [w]
    rw [chargedQPGroupCenters_last]
    dsimp only [z]
    congr 1
  have hw : Function.Injective w := by rw [hwZ]; exact hZ
  let β := groupWeights s 1 h (fun _=>beta s)
  let b := chargedQPWeightAt w β
  have hb (j : Fin (1+h)) : b (w j)=β j := chargedQPWeightAt_eval w β hw j
  have hsum : (∑ x∈Finset.univ.image w,(b x:ℂ))=((h+1:ℕ):ℂ)*(beta s:ℂ) := by
    rw [chargedQPWeightAt_sum w β hw]
    dsimp only [β]
    rw [groupWeights_sum]
    simp only [Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,Nat.cast_one]
    ring
  have hprod : trimerScalar s (h+1) z 1*(Matrix.vandermonde w).det^2≠0 := by
    exact mul_ne_zero (trimerScalar_ne s (h+1) z hz 1 (by simp))
      (pow_ne_zero _ (chargedB02Vandermonde_numeric_nonzero w hw))
  constructor
  · rw [hwZ] at hprod
    rw [mul_right_comm]
    exact mul_ne_zero hprod (sub_ne_zero.mpr hP)
  · have he := all_readout s hs h a P Ahi Bhi F z hw b hb
    dsimp only [w] at hsum hwZ
    rw [hsum,hwZ] at he
    change MvPolynomial.eval (Fin.elim0 : Fin 0→ℂ)
      (allTrimers s h z (allProjection s h a P Ahi Bhi F))=
      trimerScalar s (h+1) z 1*(((h+1:ℕ):ℂ)*(beta s:ℂ)-P)*
        (Matrix.vandermonde Z).det^2*MvPolynomial.eval Z (chargedB02HighCombination F)
    rw [he,MvPolynomial.eval_C]

end FQHEResearch.PowerQP
