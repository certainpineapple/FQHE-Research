import FQHEResearch.ChargedB02QPPairLinearCombination
import FQHEResearch.ChargedB02QHOriginalPlusD

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Actual physical arbitrary high occupation injection, nonzero-pair
branch. Only the original exact derivative-weight obstruction is
assumed nonzero; high centers are chosen by polynomial coefficient
recovery, then additional pair centers are chosen fresh. -/
theorem chargedQPTrimerPairReadout_detects
    (p h a : ℕ) (P : ℂ) (Ahi Bhi : Fin a→ℂ[X])
    (hP : (h:ℂ)*(9/11)+((p+1:ℕ):ℂ)*(1/2)≠P)
    (F : chargedB02HighIndex (0+h) a→ℂ)
    (hzero : ∀ z : Fin h→ℂ,∀ v : Fin (p+1)→ℂ,
      chargedQPLowerPairReadout p v (chargedQPTrimerReadout (2*p+1) h z
        (chargedQPTrimerPairProjection p h a P Ahi Bhi F))=0) : F=0 := by
  classical
  by_contra hF
  obtain ⟨Z,hZ,hval⟩ := chargedB02HighCombination_distinct F hF
  let z : Fin h→ℂ := fun i=>Z (Fin.cast (Nat.zero_add h).symm i)
  have hz : Function.Injective z := by
    intro i j hh
    apply Fin.ext
    have he := congrArg (fun k : Fin (0+h)=>k.val) (hZ hh)
    exact he
  have hZeq : chargedQPGroupCenters 0 h z (Fin.elim0 : Fin 0→ℂ)=Z := by
    funext i
    rw [chargedQPGroupCenters_empty]
    dsimp only [z]
    congr 1 <;> apply Fin.ext <;> rfl
  obtain ⟨v,hv,hfresh⟩ := chargedB02FreshTuple (p+1) (Finset.univ.image z)
  have hc : ∀ i j,z i≠v j := by
    intro i j he
    exact hfresh j (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  let w := chargedQPGroupCenters (p+1) h z v
  let β := chargedQPGroupWeights (p+1) h (fun _=>(1/2:ℝ))
  have hw : Function.Injective w := chargedQPGroupCenters_injective (p+1) h z v hz hv hc
  let b := chargedQPWeightAt w β
  have hb (j : Fin (p+1+h)) : b (w j)=β j := chargedQPWeightAt_eval w β hw j
  have hsum : (∑ x∈Finset.univ.image w,(b x:ℂ))=(h:ℂ)*(9/11)+((p+1:ℕ):ℂ)*(1/2) := by
    rw [chargedQPWeightAt_sum w β hw]
    dsimp only [β]
    rw [chargedQPGroupWeights_sum_complex]
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hPb : (∑ x∈Finset.univ.image w,(b x:ℂ))-P≠0 := by
    apply sub_ne_zero.mpr
    rw [hsum]
    exact hP
  let G := chargedQPTrimerPairGroups p h z v
  have hg : Function.Injective (fun i=>(G i).center) := by
    intro i j he
    apply hw
    simpa only [G,chargedQPTrimerPairGroups_center] using he
  have hcross := chargedQPGroupCross_nonzero G hg
  have hprod : chargedQPTrimerScalar h z 1*
      chargedQPLowerPairScalar p v (chargedQPTrimerWeight h z 1)*
        (Matrix.vandermonde w).det^2≠0 := by
    dsimp only [w]
    rw [chargedQPTrimerPairScalar_cross]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) hcross
  let D := chargedQPTrimerScalar h z 1*
      chargedQPLowerPairScalar p v (chargedQPTrimerWeight h z 1)*
      ((∑ x∈Finset.univ.image w,(b x:ℂ))-P)*(Matrix.vandermonde w).det^2
  have hD : D≠0 := by
    intro hd
    apply mul_ne_zero hprod hPb
    calc
      _ = D := by dsimp only [D]; ring
      _ = 0 := hd
  have he := chargedQPTrimerPairProjection_readout p h a P Ahi Bhi F z v hw b hb
  rw [hzero z v,hZeq] at he
  change (0 : MvPolynomial (Fin 0) ℂ)=MvPolynomial.C
    (D*MvPolynomial.eval Z (chargedB02HighCombination F)) at he
  exact (MvPolynomial.C_ne_zero.mpr (mul_ne_zero hD hval)) he.symm


theorem chargedQPTrimerPairProjection_injective
    (p h a : ℕ) (P : ℂ) (Ahi Bhi : Fin a→ℂ[X])
    (hP : (h:ℂ)*(9/11)+((p+1:ℕ):ℂ)*(1/2)≠P) :
    Function.Injective (chargedQPTrimerPairProjectionLinear p h a P Ahi Bhi) := by
  intro f g he
  apply sub_eq_zero.mp
  apply chargedQPTrimerPairReadout_detects p h a P Ahi Bhi hP (f-g)
  intro z v
  have hz : chargedQPTrimerPairProjectionLinear p h a P Ahi Bhi (f-g)=0 := by
    rw [map_sub,he,sub_self]
  change chargedQPTrimerPairProjection p h a P Ahi Bhi (f-g)=0 at hz
  rw [hz,map_zero,map_zero]

theorem chargedQPTrimerPairProjection_finrank
    (p h a : ℕ) (P : ℂ) (Ahi Bhi : Fin a→ℂ[X])
    (hP : (h:ℂ)*(9/11)+((p+1:ℕ):ℂ)*(1/2)≠P) :
    Module.finrank ℂ (LinearMap.range (chargedQPTrimerPairProjectionLinear p h a P Ahi Bhi))=
      Nat.choose a (0+h) := by
  rw [←(LinearEquiv.ofInjective _ (chargedQPTrimerPairProjection_injective p h a P Ahi Bhi hP)).finrank_eq,
    Module.finrank_pi_fintype]
  simp [chargedB02HighIndex_card]

end FQHEResearch
