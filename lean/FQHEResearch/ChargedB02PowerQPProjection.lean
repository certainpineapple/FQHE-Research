import FQHEResearch.ChargedB02PowerOccupiedReadout

namespace FQHEResearch.PowerQP
open Polynomial Matrix

theorem read_Cmul {m n : ℕ}
    (R : MvPolynomial (Fin m) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    (c : ℂ) (H : MvPolynomial (Fin m) ℂ) :
    R (MvPolynomial.C c*H) = MvPolynomial.C c*R H := by
  simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using R.map_smul c H

noncomputable def mixedProjection (s : ℕ) (p h a : ℕ) (P : ℂ)
    (Ahi Bhi : Fin a→ℂ[X]) :
    (chargedB02HighIndex (0+h) a→ℂ) →ₗ[ℂ] MvPolynomial (Fin (2*p+1+3*h+1)) ℂ :=
  chargedB02Superpose fun S=>
    chargedQPProjectOnList (chargedQPLabelA (p+1+h) a P Ahi)
      (chargedQPLabelB (p+1+h) a Bhi) (chargedQPLabelC (p+1+h) a)
      (chargedQPWedgeTensor (chargedQPOccupiedMatrix
        (chargedQPGroupOccupiedLabels (2*p+1) (p+1) 0 (chargedQPPairBaseEquiv p) h a
          (chargedB02HighTuple S))))
      (chargedQPTrimerList (2*p+1) h) (chargedVandermonde^s)

noncomputable def allProjection (s : ℕ) (h a : ℕ) (P : ℂ)
    (Ahi Bhi : Fin a→ℂ[X]) :
    (chargedB02HighIndex (1+h) a→ℂ) →ₗ[ℂ] MvPolynomial (Fin (2+3*h+1)) ℂ :=
  chargedB02Superpose fun S=>
    chargedQPProjectOnList (chargedQPLabelA (1+h) a P Ahi)
      (chargedQPLabelB (1+h) a Bhi) (chargedQPLabelC (1+h) a)
      (chargedQPWedgeTensor (chargedQPOccupiedMatrix
        (chargedQPGroupOccupiedLabels 2 1 1 chargedQPTrimerBaseEquiv h a
          (chargedB02HighTuple S))))
      (chargedQPTrimerList 2 h) (chargedVandermonde^s)

theorem mixed_readout (s : ℕ) (hs : 1 ≤ s)
    (p h a : ℕ) (P : ℂ) (Ahi Bhi : Fin a→ℂ[X])
    (f : chargedB02HighIndex (0+h) a→ℂ)
    (z : Fin h→ℂ) (v : Fin (p+1)→ℂ)
    (hz : Function.Injective (chargedQPGroupCenters (p+1) h z v))
    (b : ℂ→ℝ)
    (hb : ∀ j,b (chargedQPGroupCenters (p+1) h z v j)=groupWeights s (p+1) h (fun _=>gamma s) j) :
    pairs s p v
      (trimers s (2*p+1) h z (mixedProjection s p h a P Ahi Bhi f))=
      MvPolynomial.C (trimerScalar s h z 1*
        pairScalar s p v (trimerWeight s h z 1)*
        ((∑ w∈Finset.univ.image (chargedQPGroupCenters (p+1) h z v),(b w:ℂ))-P)*
        (Matrix.vandermonde (chargedQPGroupCenters (p+1) h z v)).det^2*
        MvPolynomial.eval (chargedQPGroupCenters 0 h z (Fin.elim0 : Fin 0→ℂ))
          (chargedB02HighCombination f)) := by
  classical
  let D := trimerScalar s h z 1*
        pairScalar s p v (trimerWeight s h z 1)*
        ((∑ w∈Finset.univ.image (chargedQPGroupCenters (p+1) h z v),(b w:ℂ))-P)*
        (Matrix.vandermonde (chargedQPGroupCenters (p+1) h z v)).det^2
  let Z := chargedQPGroupCenters 0 h z (Fin.elim0 : Fin 0→ℂ)
  change pairs s p v
      (trimers s (2*p+1) h z (mixedProjection s p h a P Ahi Bhi f))=
    MvPolynomial.C (D*MvPolynomial.eval Z (chargedB02HighCombination f))
  unfold mixedProjection
  simp only [chargedB02Superpose,LinearMap.coe_mk,AddHom.coe_mk,map_sum,read_Cmul]
  simp_rw [mixed_occupied s hs p h a P Ahi Bhi z v _ hz b hb]
  simp only [chargedB02HighCombination,map_sum,map_mul,MvPolynomial.eval_C,
    chargedB02HighPoly_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  dsimp only [D,Z]
  simp only [←map_mul]
  congr 1
  ring

theorem all_readout (s : ℕ) (hs : 1 ≤ s)
    (h a : ℕ) (P : ℂ) (Ahi Bhi : Fin a→ℂ[X])
    (f : chargedB02HighIndex (1+h) a→ℂ) (z : Fin (h+1)→ℂ)
    (hz : Function.Injective (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))))
    (b : ℂ→ℝ)
    (hb : ∀ j,b (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h)) j)=
      groupWeights s 1 h (fun _=>beta s) j) :
    allTrimers s h z (allProjection s h a P Ahi Bhi f)=
      MvPolynomial.C (trimerScalar s (h+1) z 1*
        ((∑ w∈Finset.univ.image (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))),(b w:ℂ))-P)*
        (Matrix.vandermonde (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h)))).det^2*
        MvPolynomial.eval (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h)))
          (chargedB02HighCombination f)) := by
  classical
  let Z := chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))
  let D := trimerScalar s (h+1) z 1*
      ((∑ w∈Finset.univ.image Z,(b w:ℂ))-P)*(Matrix.vandermonde Z).det^2
  change allTrimers s h z (allProjection s h a P Ahi Bhi f)=
    MvPolynomial.C (D*MvPolynomial.eval Z (chargedB02HighCombination f))
  unfold allProjection
  simp only [chargedB02Superpose,LinearMap.coe_mk,AddHom.coe_mk,map_sum,read_Cmul]
  simp_rw [all_occupied s hs h a P Ahi Bhi z _ hz b hb]
  simp only [chargedB02HighCombination,map_sum,map_mul,MvPolynomial.eval_C,
    chargedB02HighPoly_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  dsimp only [D,Z]
  simp only [←map_mul]
  congr 1
  ring

end FQHEResearch.PowerQP
