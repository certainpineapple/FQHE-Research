import FQHEResearch.ChargedB02QPOccupiedBlockDet

namespace FQHEResearch
open Polynomial Matrix
open scoped BigOperators

/-- Exact physical combined trimer/pair projection of one actual
occupied Slater determinant, including entire low-shell Eq6 matrix
and chosen high C alternant. Original nonzero-pair branch. -/
theorem chargedQPTrimerPair_occupied_readout
    (p h a : ℕ) (P : ℂ) (Ahi Bhi : Fin a→ℂ[X])
    (z : Fin h→ℂ) (v : Fin (p+1)→ℂ) (R : Fin (0+h)→Fin a)
    (hz : Function.Injective (chargedQPGroupCenters (p+1) h z v))
    (b : ℂ→ℝ)
    (hb : ∀ j,b (chargedQPGroupCenters (p+1) h z v j)=chargedQPGroupWeights (p+1) h (fun _=>(1/2:ℝ)) j) :
    let A := chargedQPLabelA (p+1+h) a P Ahi
    let B := chargedQPLabelB (p+1+h) a Bhi
    let C := chargedQPLabelC (p+1+h) a
    let T := chargedQPWedgeTensor (chargedQPOccupiedMatrix
      (chargedQPGroupOccupiedLabels (2*p+1) (p+1) 0 (chargedQPPairBaseEquiv p) h a R))
    chargedQPLowerPairReadout p v
      (chargedQPTrimerReadout (2*p+1) h z
        (chargedQPProjectOnList A B C T (chargedQPTrimerList (2*p+1) h)
          ((chargedVandermonde : MvPolynomial (Fin (2*p+1+3*h+1)) ℂ)^2)))=
      MvPolynomial.C
        (chargedQPTrimerScalar h z 1*chargedQPLowerPairScalar p v (chargedQPTrimerWeight h z 1)*
        ((∑ w∈Finset.univ.image (chargedQPGroupCenters (p+1) h z v),(b w:ℂ))-P)*
        (Matrix.vandermonde (chargedQPGroupCenters (p+1) h z v)).det^2*
        (Matrix.of (fun i j : Fin (0+h)=>
          (chargedQPGroupCenters 0 h z (Fin.elim0 : Fin 0→ℂ) j)^(R i).val)).det) := by
  classical
  dsimp only
  let A := chargedQPLabelA (p+1+h) a P Ahi
  let B := chargedQPLabelB (p+1+h) a Bhi
  let C := chargedQPLabelC (p+1+h) a
  let e := chargedQPPairBaseEquiv p
  let T := chargedQPWedgeTensor (chargedQPOccupiedMatrix
      (chargedQPGroupOccupiedLabels (2*p+1) (p+1) 0 e h a R))
  let F := chargedQPLowerPairCovectors A B p v
  have hAlt : chargedTensorAlt T := chargedQPWedgeTensor_alt _
  have hT : ∀ u,chargedQPTupleHighCount chargedQPLabelHigh u≠h→T u=0 := by
    intro u hu
    exact chargedQPGroupOccupiedWedge_count (2*p+1) (p+1) 0 e h a R u (by omega)
  have hL : ∀ i,chargedQPLabelHigh i=false→C i=0 :=
    chargedQPLabelC_low (p+1+h) a
  have h1 : chargedQPWeight (2*p+1+3*h+1) (1:ℂ[X])=1 := by simp [chargedQPWeight]
  have he := chargedQPTrimerPairReadout_physical A B C chargedQPLabelHigh hL p h z v T hAlt hT 1
  rw [h1,one_mul] at he
  let b₀ : Fin (p+1)→ℝ := fun _=>1/2
  have hB (j : Fin (p+1)) (r : ChargedQPLabel (p+1+h) a) (_ : chargedQPLabelHigh r=false) :
      F (e.symm (Sum.inl (Sum.inl j))) r=(B r).eval (v j) := by
    have hh := congrFun (chargedQPPairCovectors_column_B A B p v j) r
    exact hh
  have hA (j : Fin (p+1)) (r : ChargedQPLabel (p+1+h) a) (_ : chargedQPLabelHigh r=false) :
      F (e.symm (Sum.inl (Sum.inr j))) r=(A r).eval (v j)+(b₀ j:ℂ)*(B r).derivative.eval (v j) := by
    have hh := congrFun (chargedQPPairCovectors_column_A A B p v j) r
    change F (e.symm (Sum.inl (Sum.inr j))) r=chargedQPPairLowA (A r) (B r) (v j) at hh
    rw [hh]
    simp only [chargedQPPairLowA,b₀,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  have hC (j : Fin 0) (r : ChargedQPLabel (p+1+h) a) :
      F (e.symm (Sum.inr j)) r=
        (if chargedQPLabelHigh r then (C r).eval ((Fin.elim0 : Fin 0→ℂ) j) else 0) := Fin.elim0 j
  have hd := chargedQPGroupOccupied_covector_det (2*p+1) (p+1) 0 h a e P Ahi Bhi z v b₀
    (Fin.elim0 : Fin 0→ℂ) F hB hA hC b hb R
  change chargedB02CovectorEval (chargedQPTrimerCovectors A B C chargedQPLabelHigh (2*p+1) h z F) T=_ at hd
  rw [chargedQPTrimerCovectors_eval] at hd
  dsimp only [F] at hd
  rw [chargedQPLowerPairCovectors_eval] at hd
  change chargedQPLowerPairReadout p v
      (chargedQPTrimerReadout (2*p+1) h z
        (chargedQPProjectOnList A B C T (chargedQPTrimerList (2*p+1) h) (chargedVandermonde^2)))=_
  rw [he,hd,chargedQPEq6MatrixByCount_det (p+1+h) (by omega) P _ hz b]
  simp only [map_mul,map_pow]
  ring

end FQHEResearch
