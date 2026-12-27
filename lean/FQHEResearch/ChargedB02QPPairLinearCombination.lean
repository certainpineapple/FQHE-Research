import FQHEResearch.ChargedB02QPCenterWeightPhysical

namespace FQHEResearch
open Polynomial Matrix
open scoped BigOperators

theorem chargedQPGroupWeights_sum_complex (c h : ℕ) (b : Fin c→ℝ) :
    (∑ i,(chargedQPGroupWeights c h b i:ℂ))=
      (h:ℂ)*(9/11)+∑ i,(b i:ℂ) := by
  induction h with
  | zero => simp [chargedQPGroupWeights]
  | succ h ih =>
    let g : Fin ((c+h)+1)→ℂ := fun i=>(chargedQPGroupWeights c (h+1) b i:ℂ)
    change (∑ i,g i)=_
    rw [Fin.sum_univ_succ g]
    change (((9/11:ℝ):ℂ))+(∑ i : Fin (c+h),(chargedQPGroupWeights c h b i:ℂ))=_
    rw [ih]
    push_cast
    ring

/-- Actual literal cross product is nonzero for distinct centers;
group sizes never require an auxiliary geometric constraint. -/
theorem chargedQPGroupCross_nonzero {n : ℕ} (g : Fin n→ChargedQPGroup)
    (hg : Function.Injective (fun i=>(g i).center)) :
    (∏ i : Fin n,∏ j : Fin n,
      if i<j then ((g j).center-(g i).center)^(2*(g i).size*(g j).size+2) else 1)≠0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  by_cases h : i<j
  · rw [if_pos h]
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun hh=>h.ne (hg hh.symm)))
  · rw [if_neg h]
    exact one_ne_zero

/-- Physically selected arbitrary high-shell linear combination in the
nonzero-pair branch. All lower Eq6 rows are occupied; the only free
coefficients are occupations in the highest C shell. -/
noncomputable def chargedQPTrimerPairProjection (p h a : ℕ) (P : ℂ)
    (Ahi Bhi : Fin a→ℂ[X]) (f : chargedB02HighIndex (0+h) a→ℂ) :
    MvPolynomial (Fin (2*p+1+3*h+1)) ℂ :=
  ∑ S,MvPolynomial.C (f S)*
    chargedQPProjectOnList (chargedQPLabelA (p+1+h) a P Ahi)
      (chargedQPLabelB (p+1+h) a Bhi) (chargedQPLabelC (p+1+h) a)
      (chargedQPWedgeTensor (chargedQPOccupiedMatrix
        (chargedQPGroupOccupiedLabels (2*p+1) (p+1) 0 (chargedQPPairBaseEquiv p) h a
          (chargedB02HighTuple S))))
      (chargedQPTrimerList (2*p+1) h) (chargedVandermonde^2)

noncomputable def chargedQPTrimerPairProjectionLinear (p h a : ℕ) (P : ℂ)
    (Ahi Bhi : Fin a→ℂ[X]) :
    (chargedB02HighIndex (0+h) a→ℂ)→ₗ[ℂ]MvPolynomial (Fin (2*p+1+3*h+1)) ℂ where
  toFun:=chargedQPTrimerPairProjection p h a P Ahi Bhi
  map_add' f g := by
    classical
    simp only [chargedQPTrimerPairProjection,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by
    classical
    simp only [chargedQPTrimerPairProjection,Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,
      Algebra.smul_def,MvPolynomial.algebraMap_eq,Finset.mul_sum,mul_assoc]

/-- Exact linear combination of original occupied readouts. The lower
and cross factors are shared by every high occupation; the remaining
scalar is the actual high-polynomial combination evaluated at the
trimer centers, not an assumption of independent numerical samples. -/
theorem chargedQPTrimerPairProjection_readout
    (p h a : ℕ) (P : ℂ) (Ahi Bhi : Fin a→ℂ[X])
    (f : chargedB02HighIndex (0+h) a→ℂ)
    (z : Fin h→ℂ) (v : Fin (p+1)→ℂ)
    (hz : Function.Injective (chargedQPGroupCenters (p+1) h z v))
    (b : ℂ→ℝ)
    (hb : ∀ j,b (chargedQPGroupCenters (p+1) h z v j)=chargedQPGroupWeights (p+1) h (fun _=>(1/2:ℝ)) j) :
    chargedQPLowerPairReadout p v
      (chargedQPTrimerReadout (2*p+1) h z (chargedQPTrimerPairProjection p h a P Ahi Bhi f))=
      MvPolynomial.C (chargedQPTrimerScalar h z 1*
        chargedQPLowerPairScalar p v (chargedQPTrimerWeight h z 1)*
        ((∑ w∈Finset.univ.image (chargedQPGroupCenters (p+1) h z v),(b w:ℂ))-P)*
        (Matrix.vandermonde (chargedQPGroupCenters (p+1) h z v)).det^2*
        MvPolynomial.eval (chargedQPGroupCenters 0 h z (Fin.elim0 : Fin 0→ℂ))
          (chargedB02HighCombination f)) := by
  classical
  let D := chargedQPTrimerScalar h z 1*
        chargedQPLowerPairScalar p v (chargedQPTrimerWeight h z 1)*
        ((∑ w∈Finset.univ.image (chargedQPGroupCenters (p+1) h z v),(b w:ℂ))-P)*
        (Matrix.vandermonde (chargedQPGroupCenters (p+1) h z v)).det^2
  let Z := chargedQPGroupCenters 0 h z (Fin.elim0 : Fin 0→ℂ)
  change chargedQPLowerPairReadout p v
      (chargedQPTrimerReadout (2*p+1) h z (chargedQPTrimerPairProjection p h a P Ahi Bhi f))=
    MvPolynomial.C (D*MvPolynomial.eval Z (chargedB02HighCombination f))
  unfold chargedQPTrimerPairProjection
  simp only [map_sum,chargedQPTrimerReadout_Cmul,chargedQPLowerPairReadout_Cmul]
  simp_rw [chargedQPTrimerPair_occupied_readout p h a P Ahi Bhi z v _ hz b hb]
  simp only [chargedB02HighCombination,map_sum,map_mul,MvPolynomial.eval_C,
    chargedB02HighPoly_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  dsimp only [D,Z]
  simp only [←map_mul]
  congr 1 <;> ring

end FQHEResearch
