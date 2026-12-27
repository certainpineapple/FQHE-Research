import FQHEResearch.ChargedB02PowerMixedChain

namespace FQHEResearch.PowerQP
open Polynomial

noncomputable def gamma (p : ℕ) : ℝ := ((p:ℝ)-1)/2

theorem gamma_cast (p : ℕ) : (gamma p:ℂ)=chargedPowerC p := by
  simp [gamma,chargedPowerC]

noncomputable def groupWeights (s c : ℕ) :
    (h : ℕ) → (Fin c→ℝ) → Fin (c+h) → ℝ
  | 0,b => b
  | h+1,b => Fin.cons (beta s) (groupWeights s c h b)

private theorem mask_low {I : Type*} [Fintype I] [DecidableEq I]
    (high : I→Bool) (f : I→ℂ) (r : I) (hr : high r=false) :
    chargedQPLowCovector (chargedQPLowLabels I high) f r=f r := by
  simp [chargedQPLowCovector,chargedQPLowLabels,hr]

theorem groupWeights_sum (s c h : ℕ) (b : Fin c→ℝ) :
    (∑ i,(groupWeights s c h b i:ℂ))=
      (h:ℂ)*(beta s:ℂ)+∑ i,(b i:ℂ) := by
  induction h with
  | zero => simp [groupWeights]
  | succ h ih =>
    let g : Fin ((c+h)+1)→ℂ := fun i=>(groupWeights s c (h+1) b i:ℂ)
    change (∑ i,g i)=_
    rw [Fin.sum_univ_succ g]
    change ((beta s:ℂ))+(∑ i : Fin (c+h),(groupWeights s c h b i:ℂ))=_
    rw [ih]
    push_cast
    ring

theorem column_A (s : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I→ℂ[X]) (high : I→Bool) (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (F : Fin (n+1)→I→ℂ)
    (v : Fin c→ℂ) (b : Fin c→ℝ)
    (hF : ∀ j r,high r=false→F (e.symm (Sum.inl (Sum.inr j))) r=
      (A r).eval (v j)+(b j:ℂ)*(B r).derivative.eval (v j))
    (h : ℕ) (z : Fin h→ℂ) (j : Fin (c+h)) (r : I) (hr : high r=false) :
    chargedQPTrimerCovectors (trimerA s A B) B C high n h z F
      (chargedQPGroupColumnDecode n c k e h (Sum.inl (Sum.inr j))) r=
        (A r).eval (chargedQPGroupCenters c h z v j)+
          (groupWeights s c h b j:ℂ)*(B r).derivative.eval (chargedQPGroupCenters c h z v j) := by
  induction h with
  | zero => exact hF j r hr
  | succ h ih =>
    refine Fin.cases ?_ ?_ j
    · simp only [chargedQPGroupColumnDecode,chargedQPTrimerCovectors,chargedQPGroupCenters,
        groupWeights,Fin.cases_zero,Fin.cons_zero,mask_low high _ r hr,trimerA_eval]
    · intro j
      simp only [chargedQPGroupColumnDecode,Fin.cases_succ,chargedQPTrimerCovectors,
        chargedQPGroupCenters,groupWeights,Fin.cons_succ,ih,Fin.tail]

theorem occupied_det (s : ℕ)
    (n c k h a : ℕ) (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k))
    (P : ℂ) (Ahi Bhi : Fin a→ℂ[X]) (z : Fin h→ℂ)
    (v : Fin c→ℂ) (b₀ : Fin c→ℝ) (vC : Fin k→ℂ)
    (F : Fin (n+1)→ChargedQPLabel (c+h) a→ℂ)
    (hB : ∀ j r,chargedQPLabelHigh r=false→F (e.symm (Sum.inl (Sum.inl j))) r=
      (chargedQPLabelB (c+h) a Bhi r).eval (v j))
    (hA : ∀ j r,chargedQPLabelHigh r=false→F (e.symm (Sum.inl (Sum.inr j))) r=
      (chargedQPLabelA (c+h) a P Ahi r).eval (v j)+
        (b₀ j:ℂ)*(chargedQPLabelB (c+h) a Bhi r).derivative.eval (v j))
    (hC : ∀ j r,F (e.symm (Sum.inr j)) r=
      (if chargedQPLabelHigh r then (chargedQPLabelC (c+h) a r).eval (vC j) else 0))
    (b : ℂ→ℝ)
    (hb : ∀ j,b (chargedQPGroupCenters c h z v j)=groupWeights s c h b₀ j)
    (R : Fin (k+h)→Fin a) :
    let T := chargedQPWedgeTensor
      (chargedQPOccupiedMatrix (chargedQPGroupOccupiedLabels n c k e h a R))
    chargedB02CovectorEval
      (chargedQPTrimerCovectors (trimerA s (chargedQPLabelA (c+h) a P Ahi)
        (chargedQPLabelB (c+h) a Bhi))
        (chargedQPLabelB (c+h) a Bhi) (chargedQPLabelC (c+h) a)
        chargedQPLabelHigh n h z F) T=
      (chargedQPEq6MatrixByCount (c+h) P (chargedQPGroupCenters c h z v) b).det*
      (Matrix.of (fun i j : Fin (k+h)=>(chargedQPGroupCenters k h z vC j)^(R i).val)).det := by
  classical
  dsimp only
  let E := chargedQPGroupColumnEquiv n c k e h
  let A := chargedQPLabelA (c+h) a P Ahi
  let B := chargedQPLabelB (c+h) a Bhi
  let C := chargedQPLabelC (c+h) a
  let V := chargedQPTrimerCovectors (trimerA s A B) B C chargedQPLabelHigh n h z F
  let r := chargedQPGroupOccupiedLabels n c k e h a R
  let M := chargedQPOccupiedMatrix r*Matrix.of (fun t i=>V i t)
  let L := chargedQPEq6MatrixByCount (c+h) P (chargedQPGroupCenters c h z v) b
  let H : Matrix (Fin (k+h)) (Fin (k+h)) ℂ :=
    fun i j=>(chargedQPGroupCenters k h z vC j)^(R i).val
  let X : Matrix (Fin (k+h)) (Fin (c+h)⊕Fin (c+h)) ℂ :=
    fun i j=>V (E.symm (Sum.inl j)) (Sum.inr (R i))
  have hrL (i : Fin (c+h)⊕Fin (c+h)) : r (E.symm (Sum.inl i))=Sum.inl i :=
    chargedQPGroupOccupiedLabels_low n c k e h a R i
  have hrH (i : Fin (k+h)) : r (E.symm (Sum.inr i))=Sum.inr (R i) :=
    chargedQPGroupOccupiedLabels_high n c k e h a R i
  have he : M.submatrix E.symm E.symm=Matrix.fromBlocks L 0 X H := by
    ext i j
    change M (E.symm i) (E.symm j)=_
    unfold M
    rw [chargedQPOccupiedMatrix_apply]
    cases i with
    | inl i =>
      rw [hrL]
      cases j with
      | inl j =>
        cases j with
        | inl j =>
          have hh := chargedQPGroupCovectors_column_B (trimerA s A B) B C chargedQPLabelHigh n c k e F v hB h z j
            (Sum.inl i) rfl
          exact hh
        | inr j =>
          have hh := column_A s A B C chargedQPLabelHigh n c k e F v b₀ hA h z j
            (Sum.inl i) rfl
          change V (E.symm (Sum.inl (Sum.inr j))) (Sum.inl i)=
            (A (Sum.inl i)).eval (chargedQPGroupCenters c h z v j)+
              (b (chargedQPGroupCenters c h z v j):ℂ)*
                (B (Sum.inl i)).derivative.eval (chargedQPGroupCenters c h z v j)
          rw [hb j]
          exact hh
      | inr j =>
        have hh := chargedQPGroupCovectors_column_C (trimerA s A B) B C chargedQPLabelHigh n c k e F vC hC h z j (Sum.inl i)
        simpa only [chargedQPLabelHigh,if_false,Bool.false_eq_true,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply] using hh
    | inr i =>
      rw [hrH]
      cases j with
      | inl j => rfl
      | inr j =>
        have hh := chargedQPGroupCovectors_column_C (trimerA s A B) B C chargedQPLabelHigh n c k e F vC hC h z j (Sum.inr (R i))
        simpa only [C,chargedQPLabelHigh,if_true,chargedQPLabelC,eval_pow,eval_X,
          Matrix.fromBlocks_apply₂₂,H] using hh
  rw [chargedQPCovectorEval_wedge]
  change M.det=L.det*H.det
  calc
    _ = (M.submatrix E.symm E.symm).det := (Matrix.det_submatrix_equiv_self E.symm M).symm
    _ = _ := by rw [he,Matrix.det_fromBlocks_zero₁₂]

end FQHEResearch.PowerQP
