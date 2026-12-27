import FQHEResearch.ChargedB02PowerOccupiedDet

namespace FQHEResearch.PowerQP
open Polynomial

theorem mixed_occupied (s : ℕ) (hs : 1 ≤ s)
    (p h a : ℕ) (P : ℂ) (Ahi Bhi : Fin a→ℂ[X])
    (z : Fin h→ℂ) (v : Fin (p+1)→ℂ) (R : Fin (0+h)→Fin a)
    (hz : Function.Injective (chargedQPGroupCenters (p+1) h z v))
    (b : ℂ→ℝ)
    (hb : ∀ j,b (chargedQPGroupCenters (p+1) h z v j)=groupWeights s (p+1) h (fun _=>gamma s) j) :
    let A := chargedQPLabelA (p+1+h) a P Ahi
    let B := chargedQPLabelB (p+1+h) a Bhi
    let C := chargedQPLabelC (p+1+h) a
    let T := chargedQPWedgeTensor (chargedQPOccupiedMatrix
      (chargedQPGroupOccupiedLabels (2*p+1) (p+1) 0 (chargedQPPairBaseEquiv p) h a R))
    pairs s p v
      (trimers s (2*p+1) h z
        (chargedQPProjectOnList A B C T (chargedQPTrimerList (2*p+1) h)
          ((chargedVandermonde : MvPolynomial (Fin (2*p+1+3*h+1)) ℂ)^s)))=
      MvPolynomial.C
        (trimerScalar s h z 1*pairScalar s p v (trimerWeight s h z 1)*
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
  let F := chargedQPLowerPairCovectors (pairA s A B) B p v
  have hAlt : chargedTensorAlt T := chargedQPWedgeTensor_alt _
  have hT : ∀ u,chargedQPTupleHighCount chargedQPLabelHigh u≠h→T u=0 := by
    intro u hu
    exact chargedQPGroupOccupiedWedge_count (2*p+1) (p+1) 0 e h a R u (by omega)
  have hL : ∀ i,chargedQPLabelHigh i=false→C i=0 :=
    chargedQPLabelC_low (p+1+h) a
  have h1 : chargedQPWeight (2*p+1+3*h+1) (1:ℂ[X])=1 := by simp [chargedQPWeight]
  have he := mixed_physical s hs A B C chargedQPLabelHigh hL p h z v T hAlt hT 1
  rw [h1,one_mul] at he
  let b₀ : Fin (p+1)→ℝ := fun _=>gamma s
  have hB (j : Fin (p+1)) (r : ChargedQPLabel (p+1+h) a) (_ : chargedQPLabelHigh r=false) :
      F (e.symm (Sum.inl (Sum.inl j))) r=(B r).eval (v j) := by
    have hh := congrFun (chargedQPPairCovectors_column_B (pairA s A B) B p v j) r
    exact hh
  have hA (j : Fin (p+1)) (r : ChargedQPLabel (p+1+h) a) (_ : chargedQPLabelHigh r=false) :
      F (e.symm (Sum.inl (Sum.inr j))) r=(A r).eval (v j)+(b₀ j:ℂ)*(B r).derivative.eval (v j) := by
    have hh := congrFun (chargedQPPairCovectors_column_A (pairA s A B) B p v j) r
    change F (e.symm (Sum.inl (Sum.inr j))) r=chargedQPPairLowA (pairA s A B r) (B r) (v j) at hh
    rw [hh]
    simp only [pairA_eval,b₀,gamma_cast]
  have hC (j : Fin 0) (r : ChargedQPLabel (p+1+h) a) :
      F (e.symm (Sum.inr j)) r=
        (if chargedQPLabelHigh r then (C r).eval ((Fin.elim0 : Fin 0→ℂ) j) else 0) := Fin.elim0 j
  have hd := occupied_det s (2*p+1) (p+1) 0 h a e P Ahi Bhi z v b₀
    (Fin.elim0 : Fin 0→ℂ) F hB hA hC b hb R
  change chargedB02CovectorEval (chargedQPTrimerCovectors (trimerA s A B) B C chargedQPLabelHigh (2*p+1) h z F) T=_ at hd
  rw [chargedQPTrimerCovectors_eval] at hd
  dsimp only [F] at hd
  rw [chargedQPLowerPairCovectors_eval] at hd
  change pairs s p v
      (trimers s (2*p+1) h z
        (chargedQPProjectOnList A B C T (chargedQPTrimerList (2*p+1) h) (chargedVandermonde^s)))=_
  rw [he,hd,chargedQPEq6MatrixByCount_det (p+1+h) (by omega) P _ hz b]
  simp only [map_mul,map_pow]
  ring

theorem all_occupied (s : ℕ) (hs : 1 ≤ s)
    (h a : ℕ) (P : ℂ) (Ahi Bhi : Fin a→ℂ[X])
    (z : Fin (h+1)→ℂ) (R : Fin (1+h)→Fin a)
    (hz : Function.Injective
      (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))))
    (b : ℂ→ℝ)
    (hb : ∀ j,b (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h)) j)=
      groupWeights s 1 h (fun _=>beta s) j) :
    let A := chargedQPLabelA (1+h) a P Ahi
    let B := chargedQPLabelB (1+h) a Bhi
    let C := chargedQPLabelC (1+h) a
    let T := chargedQPWedgeTensor (chargedQPOccupiedMatrix
      (chargedQPGroupOccupiedLabels 2 1 1 chargedQPTrimerBaseEquiv h a R))
    allTrimers s h z
      (chargedQPProjectOnList A B C T (chargedQPTrimerList 2 h)
        ((chargedVandermonde : MvPolynomial (Fin (2+3*h+1)) ℂ)^s))=
      MvPolynomial.C
        (trimerScalar s (h+1) z 1*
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
  let F := chargedQPAllTrimerCovectors (trimerA s A B) B C chargedQPLabelHigh 0 v
  have hAlt : chargedTensorAlt T := chargedQPWedgeTensor_alt _
  have hT : ∀ u,chargedQPTupleHighCount chargedQPLabelHigh u≠h+1→T u=0 := by
    intro u hu
    exact chargedQPGroupOccupiedWedge_count 2 1 1 e h a R u (by omega)
  have hL : ∀ i,chargedQPLabelHigh i=false→C i=0 := chargedQPLabelC_low (1+h) a
  have h1 : chargedQPWeight (2+3*h+1) (1:ℂ[X])=1 := by simp [chargedQPWeight]
  have he := all_physical s hs A B C chargedQPLabelHigh hL h z T hAlt hT 1
  rw [h1,one_mul] at he
  let b₀ : Fin 1→ℝ := fun _=>beta s
  have hB (j : Fin 1) (r : ChargedQPLabel (1+h) a) (hr : chargedQPLabelHigh r=false) :
      F (e.symm (Sum.inl (Sum.inl j))) r=(B r).eval (v j) := by
    change chargedQPLowCovector (chargedQPLowLabels (ChargedQPLabel (1+h) a) chargedQPLabelHigh)
      (fun i=>(B i).eval (v 0)) r=(B r).eval (v j)
    simp [chargedQPLowCovector,chargedQPLowLabels,hr,v]
  have hA (j : Fin 1) (r : ChargedQPLabel (1+h) a) (hr : chargedQPLabelHigh r=false) :
      F (e.symm (Sum.inl (Sum.inr j))) r=(A r).eval (v j)+(b₀ j:ℂ)*(B r).derivative.eval (v j) := by
    change chargedQPLowCovector (chargedQPLowLabels (ChargedQPLabel (1+h) a) chargedQPLabelHigh)
      (fun i=>chargedQPTrimerLowA (trimerA s A B i) (B i) (v 0)) r=_
    simp [chargedQPLowCovector,chargedQPLowLabels,hr,v,b₀,trimerA_eval]
  have hC (j : Fin 1) (r : ChargedQPLabel (1+h) a) :
      F (e.symm (Sum.inr j)) r=(if chargedQPLabelHigh r then (C r).eval (v j) else 0) := by
    change chargedQPLowCovector (chargedQPHighLabels (ChargedQPLabel (1+h) a) chargedQPLabelHigh)
      (fun i=>(C i).eval (v 0)) r=_
    cases hh : chargedQPLabelHigh r <;> simp [chargedQPLowCovector,chargedQPHighLabels,hh,v]
  have hd := occupied_det s 2 1 1 h a e P Ahi Bhi zz v b₀ v F
    hB hA hC b hb R
  change chargedB02CovectorEval (chargedQPTrimerCovectors (trimerA s A B) B C chargedQPLabelHigh 2 h zz F) T=_ at hd
  have hcol : chargedQPAllTrimerCovectors (trimerA s A B) B C chargedQPLabelHigh h z=
      chargedQPTrimerCovectors (trimerA s A B) B C chargedQPLabelHigh 2 h zz F :=
    chargedQPAllTrimerCovectors_prefix (trimerA s A B) B C chargedQPLabelHigh h z
  rw [←hcol,chargedQPAllTrimerCovectors_eval] at hd
  change allTrimers s h z
    (chargedQPProjectOnList A B C T (chargedQPTrimerList 2 h) (chargedVandermonde^s))=_
  rw [he,hd,chargedQPEq6MatrixByCount_det (1+h) (by omega) P _ hz b]
  simp only [map_mul,map_pow]
  ring

end FQHEResearch.PowerQP
