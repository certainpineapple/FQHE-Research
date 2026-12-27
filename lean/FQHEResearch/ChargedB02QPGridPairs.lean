import FQHEResearch.ChargedB02GridRecovery
import FQHEResearch.ChargedB02QPPairInjectivity

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-! Mixed trimer/pair branch of B.11 at Jastrow exponent 2.
There are h trimers and k+1 pairs. Only the trimer centers vary.
The pair centers are fixed outside the interpolation grid. -/

noncomputable def chargedB02QPMixedFactor (k h : ℕ) (P : ℂ)
    (z : Fin h→ℂ) (v : Fin (k+1)→ℂ) : ℂ :=
  chargedQPTrimerScalar h z 1*chargedQPLowerPairScalar k v (chargedQPTrimerWeight h z 1)*
    ((h:ℂ)*(9/11)+((k+1:ℕ):ℂ)*(1/2)-P)*
    (Matrix.vandermonde (chargedQPGroupCenters (k+1) h z v)).det^2

noncomputable def chargedB02QPMixedDecoder (k h a : ℕ) (P : ℂ) :
    MvPolynomial (Fin (2*k+1+3*h+1)) ℂ→ₗ[ℂ](chargedB02HighIndex (0+h) a→ℂ) :=
  let v := chargedB02Extra a (k+1)
  let trim := fun Z : Fin (0+h)→ℂ=>fun i : Fin h=>Z (Fin.cast (Nat.zero_add h).symm i)
  chargedB02GridRecover a
    (fun Z=>(chargedB02Eval (Fin.elim0 : Fin 0→ℂ)).comp
      ((chargedQPLowerPairReadout k v).comp (chargedQPTrimerReadout (2*k+1) h (trim Z))))
    (fun Z=>chargedB02QPMixedFactor k h P (trim Z) v)

theorem chargedB02QPMixedDecoder_apply (k h a : ℕ) (P : ℂ)
    (hP : (h:ℂ)*(9/11)+((k+1:ℕ):ℂ)*(1/2)≠P)
    (Ahi Bhi : Fin a→ℂ[X]) (F : chargedB02HighIndex (0+h) a→ℂ) :
    chargedB02QPMixedDecoder k h a P
      (chargedQPTrimerPairProjectionLinear k h a P Ahi Bhi F)=F := by
  classical
  unfold chargedB02QPMixedDecoder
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
  let β := chargedQPGroupWeights (k+1) h (fun _=>(1/2:ℝ))
  have hw : Function.Injective w := chargedQPGroupCenters_injective (k+1) h z v hz
    (chargedB02Extra_injective _ _) hc
  let b := chargedQPWeightAt w β
  have hb (j : Fin (k+1+h)) : b (w j)=β j := chargedQPWeightAt_eval w β hw j
  have hsum : (∑ x∈Finset.univ.image w,(b x:ℂ))=(h:ℂ)*(9/11)+((k+1:ℕ):ℂ)*(1/2) := by
    rw [chargedQPWeightAt_sum w β hw]
    dsimp only [β]
    rw [chargedQPGroupWeights_sum_complex]
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  let G := chargedQPTrimerPairGroups k h z v
  have hg : Function.Injective (fun i=>(G i).center) := by
    intro i j he
    apply hw
    simpa only [G,chargedQPTrimerPairGroups_center] using he
  have hprod : chargedQPTrimerScalar h z 1*
      chargedQPLowerPairScalar k v (chargedQPTrimerWeight h z 1)*
        (Matrix.vandermonde w).det^2≠0 := by
    dsimp only [w]
    rw [chargedQPTrimerPairScalar_cross]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
      (chargedQPGroupCross_nonzero G hg)
  constructor
  · change chargedB02QPMixedFactor k h P z v≠0
    unfold chargedB02QPMixedFactor
    rw [mul_right_comm]
    exact mul_ne_zero hprod (sub_ne_zero.mpr hP)
  · have he := chargedQPTrimerPairProjection_readout k h a P Ahi Bhi F z v hw b hb
    dsimp only [w] at hsum
    rw [hZeq,hsum] at he
    change MvPolynomial.eval (Fin.elim0 : Fin 0→ℂ)
      (chargedQPLowerPairReadout k v (chargedQPTrimerReadout (2*k+1) h z
        (chargedQPTrimerPairProjection k h a P Ahi Bhi F)))=
      chargedB02QPMixedFactor k h P z v * MvPolynomial.eval Z (chargedB02HighCombination F)
    rw [he,MvPolynomial.eval_C]
    rfl

end FQHEResearch
