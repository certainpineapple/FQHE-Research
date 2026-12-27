import FQHEResearch.ChargedB02QPTrimerPairOccupiedReadout

namespace FQHEResearch
open Polynomial Matrix
open scoped BigOperators

/-- Splitting the true all-trimer covector order into a trimer prefix
and its actual final trimer, without introducing dummy spectators. -/
theorem chargedQPAllTrimerCovectors_prefix {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I→ℂ[X]) (high : I→Bool) (h : ℕ) (z : Fin (h+1)→ℂ) :
    chargedQPAllTrimerCovectors A B C high h z=
      chargedQPTrimerCovectors A B C high 2 h (fun i=>z i.castSucc)
        (chargedQPAllTrimerCovectors A B C high 0 (fun _=>z (Fin.last h))) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [chargedQPAllTrimerCovectors,chargedQPTrimerCovectors]
    have ht : Fin.tail (fun i : Fin (h+1)=>z i.castSucc)=
        (fun i : Fin h=>(Fin.tail z) i.castSucc) := by
      funext i
      rfl
    have hlast : z (Fin.last (h+1))=(Fin.tail z) (Fin.last h) := rfl
    rw [ht,hlast,ih (Fin.tail z)] <;> rfl

/-- The actual entirely-trimer occupied Slater determinant readout,
including original n=3d. All centers are trimer centers. -/
theorem chargedQPAllTrimer_occupied_readout
    (h a : ℕ) (P : ℂ) (Ahi Bhi : Fin a→ℂ[X])
    (z : Fin (h+1)→ℂ) (R : Fin (1+h)→Fin a)
    (hz : Function.Injective
      (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))))
    (b : ℂ→ℝ)
    (hb : ∀ j,b (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h)) j)=
      chargedQPGroupWeights 1 h (fun _=>(9/11:ℝ)) j) :
    let A := chargedQPLabelA (1+h) a P Ahi
    let B := chargedQPLabelB (1+h) a Bhi
    let C := chargedQPLabelC (1+h) a
    let T := chargedQPWedgeTensor (chargedQPOccupiedMatrix
      (chargedQPGroupOccupiedLabels 2 1 1 chargedQPTrimerBaseEquiv h a R))
    chargedQPAllTrimerReadout h z
      (chargedQPProjectOnList A B C T (chargedQPTrimerList 2 h)
        ((chargedVandermonde : MvPolynomial (Fin (2+3*h+1)) ℂ)^2))=
      MvPolynomial.C
        (chargedQPAllTrimerScalar h z 1*
        ((∑ w∈Finset.univ.image (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))),(b w:ℂ))-P)*
        (Matrix.vandermonde (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h)))).det^2*
        (Matrix.of (fun i j : Fin (1+h)=>
          (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h)) j)^(R i).val)).det) := by
  classical
  dsimp only
  let A := chargedQPLabelA (1+h) a P Ahi
  let B := chargedQPLabelB (1+h) a Bhi
  let C := chargedQPLabelC (1+h) a
  let e := chargedQPTrimerBaseEquiv
  let T := chargedQPWedgeTensor (chargedQPOccupiedMatrix
      (chargedQPGroupOccupiedLabels 2 1 1 e h a R))
  let zz : Fin h→ℂ := fun i=>z i.castSucc
  let v : Fin 1→ℂ := fun _=>z (Fin.last h)
  let F := chargedQPAllTrimerCovectors A B C chargedQPLabelHigh 0 v
  have hAlt : chargedTensorAlt T := chargedQPWedgeTensor_alt _
  have hT : ∀ u,chargedQPTupleHighCount chargedQPLabelHigh u≠h+1→T u=0 := by
    intro u hu
    exact chargedQPGroupOccupiedWedge_count 2 1 1 e h a R u (by omega)
  have hL : ∀ i,chargedQPLabelHigh i=false→C i=0 := chargedQPLabelC_low (1+h) a
  have h1 : chargedQPWeight (2+3*h+1) (1:ℂ[X])=1 := by simp [chargedQPWeight]
  have he := chargedQPAllTrimerReadout_physical A B C chargedQPLabelHigh hL h z T hAlt hT 1
  rw [h1,one_mul] at he
  let b₀ : Fin 1→ℝ := fun _=>9/11
  have hB (j : Fin 1) (r : ChargedQPLabel (1+h) a) (hr : chargedQPLabelHigh r=false) :
      F (e.symm (Sum.inl (Sum.inl j))) r=(B r).eval (v j) := by
    change chargedQPLowCovector (chargedQPLowLabels (ChargedQPLabel (1+h) a) chargedQPLabelHigh)
      (fun i=>(B i).eval (v 0)) r=(B r).eval (v j)
    simp [chargedQPLowCovector,chargedQPLowLabels,hr,v]
  have hA (j : Fin 1) (r : ChargedQPLabel (1+h) a) (hr : chargedQPLabelHigh r=false) :
      F (e.symm (Sum.inl (Sum.inr j))) r=(A r).eval (v j)+(b₀ j:ℂ)*(B r).derivative.eval (v j) := by
    change chargedQPLowCovector (chargedQPLowLabels (ChargedQPLabel (1+h) a) chargedQPLabelHigh)
      (fun i=>chargedQPTrimerLowA (A i) (B i) (v 0)) r=_
    simp [chargedQPLowCovector,chargedQPLowLabels,hr,v,b₀,chargedQPTrimerLowA]
    <;> push_cast <;> ring
  have hC (j : Fin 1) (r : ChargedQPLabel (1+h) a) :
      F (e.symm (Sum.inr j)) r=(if chargedQPLabelHigh r then (C r).eval (v j) else 0) := by
    change chargedQPLowCovector (chargedQPHighLabels (ChargedQPLabel (1+h) a) chargedQPLabelHigh)
      (fun i=>(C i).eval (v 0)) r=_
    cases hh : chargedQPLabelHigh r <;> simp [chargedQPLowCovector,chargedQPHighLabels,hh,v]
  have hd := chargedQPGroupOccupied_covector_det 2 1 1 h a e P Ahi Bhi zz v b₀ v F
    hB hA hC b hb R
  change chargedB02CovectorEval (chargedQPTrimerCovectors A B C chargedQPLabelHigh 2 h zz F) T=_ at hd
  have hcol : chargedQPAllTrimerCovectors A B C chargedQPLabelHigh h z=
      chargedQPTrimerCovectors A B C chargedQPLabelHigh 2 h zz F :=
    chargedQPAllTrimerCovectors_prefix A B C chargedQPLabelHigh h z
  rw [←hcol,chargedQPAllTrimerCovectors_eval] at hd
  change chargedQPAllTrimerReadout h z
    (chargedQPProjectOnList A B C T (chargedQPTrimerList 2 h) (chargedVandermonde^2))=_
  rw [he,hd,chargedQPEq6MatrixByCount_det (1+h) (by omega) P _ hz b]
  simp only [map_mul,map_pow]
  ring

end FQHEResearch
