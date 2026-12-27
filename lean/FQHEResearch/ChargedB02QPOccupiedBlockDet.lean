import FQHEResearch.ChargedB02QPOccupiedMatrixCount

namespace FQHEResearch
open Polynomial Matrix
open scoped BigOperators

noncomputable def chargedQPEq6AByCount (P : ℂ) : (c : ℕ)→(Fin c⊕Fin c)→ℂ[X]
  | 0,Sum.inl i=>Fin.elim0 i
  | 0,Sum.inr i=>Fin.elim0 i
  | n+1,i=>chargedQPEq6LowA n P i

noncomputable def chargedQPEq6BByCount : (c : ℕ)→(Fin c⊕Fin c)→ℂ[X]
  | 0,Sum.inl i=>Fin.elim0 i
  | 0,Sum.inr i=>Fin.elim0 i
  | n+1,i=>chargedQPEq6LowB n i

noncomputable def chargedQPEq6MatrixByCount (c : ℕ) (P : ℂ) (z : Fin c→ℂ) (b : ℂ→ℝ) :
    Matrix (Fin c⊕Fin c) (Fin c⊕Fin c) ℂ :=
  fun i j=>match j with
    | Sum.inl k=>(chargedQPEq6BByCount c i).eval (z k)
    | Sum.inr k=>(chargedQPEq6AByCount P c i).eval (z k)+
      (b (z k):ℂ)*(chargedQPEq6BByCount c i).derivative.eval (z k)

theorem chargedQPEq6MatrixByCount_det (c : ℕ) (hc : 0<c) (P : ℂ)
    (z : Fin c→ℂ) (hz : Function.Injective z) (b : ℂ→ℝ) :
    (chargedQPEq6MatrixByCount c P z b).det=
      ((∑ w∈Finset.univ.image z,(b w:ℂ))-P)*(Matrix.vandermonde z).det^2 := by
  cases c with
  | zero => omega
  | succ n =>
    have he : chargedQPEq6MatrixByCount (n+1) P z b=chargedQPEq6LowMatrix n P z b := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [he]
    exact chargedQPEq6LowMatrix_det n P z hz b

/-- True lower Eq6 rows, arbitrary A/B of third-shell rows, and exact
highest-C monomial coordinate for those rows. The final determinant
will be independent of the arbitrary high A/B components. -/
noncomputable def chargedQPLabelA (c a : ℕ) (P : ℂ) (Ahi : Fin a→ℂ[X]) :
    ChargedQPLabel c a→ℂ[X]
  | Sum.inl i=>chargedQPEq6AByCount P c i
  | Sum.inr i=>Ahi i

noncomputable def chargedQPLabelB (c a : ℕ) (Bhi : Fin a→ℂ[X]) :
    ChargedQPLabel c a→ℂ[X]
  | Sum.inl i=>chargedQPEq6BByCount c i
  | Sum.inr i=>Bhi i

noncomputable def chargedQPLabelC (c a : ℕ) : ChargedQPLabel c a→ℂ[X]
  | Sum.inl _=>0
  | Sum.inr i=>X^i.val

theorem chargedQPLabelC_low (c a : ℕ) (i : ChargedQPLabel c a)
    (hi : chargedQPLabelHigh i=false) : chargedQPLabelC c a i=0 := by
  cases i with
  | inl i => rfl
  | inr i => simp [chargedQPLabelHigh] at hi

/-- Exact block determinant of the actual occupied wedge against the
actual group covectors, allowing either physical base (pairs or final
trimer). Lower block is exactly Eq6 evaluations, high block is the
chosen highest-C alternant. High A/B entries are irrelevant. -/
theorem chargedQPGroupOccupied_covector_det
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
    (hb : ∀ j,b (chargedQPGroupCenters c h z v j)=chargedQPGroupWeights c h b₀ j)
    (R : Fin (k+h)→Fin a) :
    let T := chargedQPWedgeTensor
      (chargedQPOccupiedMatrix (chargedQPGroupOccupiedLabels n c k e h a R))
    chargedB02CovectorEval
      (chargedQPTrimerCovectors (chargedQPLabelA (c+h) a P Ahi)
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
  let V := chargedQPTrimerCovectors A B C chargedQPLabelHigh n h z F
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
          have hh := chargedQPGroupCovectors_column_B A B C chargedQPLabelHigh n c k e F v hB h z j
            (Sum.inl i) rfl
          exact hh
        | inr j =>
          have hh := chargedQPGroupCovectors_column_A A B C chargedQPLabelHigh n c k e F v b₀ hA h z j
            (Sum.inl i) rfl
          change V (E.symm (Sum.inl (Sum.inr j))) (Sum.inl i)=
            (A (Sum.inl i)).eval (chargedQPGroupCenters c h z v j)+
              (b (chargedQPGroupCenters c h z v j):ℂ)*
                (B (Sum.inl i)).derivative.eval (chargedQPGroupCenters c h z v j)
          rw [hb j]
          exact hh
      | inr j =>
        have hh := chargedQPGroupCovectors_column_C A B C chargedQPLabelHigh n c k e F vC hC h z j (Sum.inl i)
        simpa only [chargedQPLabelHigh,if_false,Bool.false_eq_true,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply] using hh
    | inr i =>
      rw [hrH]
      cases j with
      | inl j => rfl
      | inr j =>
        have hh := chargedQPGroupCovectors_column_C A B C chargedQPLabelHigh n c k e F vC hC h z j (Sum.inr (R i))
        simpa only [C,chargedQPLabelHigh,if_true,chargedQPLabelC,eval_pow,eval_X,
          Matrix.fromBlocks_apply₂₂,H] using hh
  rw [chargedQPCovectorEval_wedge]
  change M.det=L.det*H.det
  calc
    _ = (M.submatrix E.symm E.symm).det := (Matrix.det_submatrix_equiv_self E.symm M).symm
    _ = _ := by rw [he,Matrix.det_fromBlocks_zero₁₂]

end FQHEResearch
