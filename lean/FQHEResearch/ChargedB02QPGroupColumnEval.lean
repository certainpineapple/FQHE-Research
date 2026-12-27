import FQHEResearch.ChargedB02QPGroupColumnOrder

namespace FQHEResearch
open Polynomial

/-- Prefix trimer centers and their exact derivative weights to the
base pair/terminal-trimer center lists. -/
def chargedQPGroupCenters (c : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→(Fin c→ℂ)→Fin (c+h)→ℂ
  | 0,_,v=>v
  | h+1,z,v=>Fin.cons (z 0) (chargedQPGroupCenters c h (Fin.tail z) v)

noncomputable def chargedQPGroupWeights (c : ℕ) :
    (h : ℕ)→(Fin c→ℝ)→Fin (c+h)→ℝ
  | 0,b=>b
  | h+1,b=>Fin.cons (9/11:ℝ) (chargedQPGroupWeights c h b)

private theorem chargedQPMask_low_apply {I : Type*} [Fintype I] [DecidableEq I]
    (high : I→Bool) (f : I→ℂ) (r : I) (hr : high r=false) :
    chargedQPLowCovector (chargedQPLowLabels I high) f r=f r := by
  simp [chargedQPLowCovector,chargedQPLowLabels,hr]

private theorem chargedQPMask_high_apply {I : Type*} [Fintype I] [DecidableEq I]
    (high : I→Bool) (f : I→ℂ) (r : I) :
    chargedQPLowCovector (chargedQPHighLabels I high) f r=(if high r then f r else 0) := by
  cases e : high r <;> simp [chargedQPLowCovector,chargedQPHighLabels,e]

/-- Under exact pair column decoding, the physical low B covectors
are precisely evaluations at their own centers. -/
theorem chargedQPPairCovectors_column_B {I : Type*} (A B : I→ℂ[X])
    (p : ℕ) (v : Fin (p+1)→ℂ) (j : Fin (p+1)) :
    chargedQPLowerPairCovectors A B p v (chargedQPPairColumnDecode (p+1) (Sum.inl j))=
      fun r=>(B r).eval (v j) := by
  induction p with
  | zero =>
    have hj : j=0 := by apply Fin.ext; have hv := j.isLt; change j.val=0; omega
    subst j
    rfl
  | succ p ih =>
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k
      simp only [chargedQPPairColumnDecode,Fin.cases_succ,chargedQPLowerPairCovectors,
        Fin.cons_succ,ih,Fin.tail]
      exact ih (Fin.tail v) k

theorem chargedQPPairCovectors_column_A {I : Type*} (A B : I→ℂ[X])
    (p : ℕ) (v : Fin (p+1)→ℂ) (j : Fin (p+1)) :
    chargedQPLowerPairCovectors A B p v (chargedQPPairColumnDecode (p+1) (Sum.inr j))=
      fun r=>chargedQPPairLowA (A r) (B r) (v j) := by
  induction p with
  | zero =>
    have hj : j=0 := by apply Fin.ext; have hv := j.isLt; change j.val=0; omega
    subst j
    rfl
  | succ p ih =>
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k
      simp only [chargedQPPairColumnDecode,Fin.cases_succ,chargedQPLowerPairCovectors,
        Fin.cons_succ,ih,Fin.tail]
      exact ih (Fin.tail v) k

/-- Full physical low-column B evaluation after exact group reindex,
for an actual lower row. The base can be pairs or a final trimer. -/
theorem chargedQPGroupCovectors_column_B {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I→ℂ[X]) (high : I→Bool) (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (F : Fin (n+1)→I→ℂ)
    (v : Fin c→ℂ)
    (hF : ∀ j r,high r=false→F (e.symm (Sum.inl (Sum.inl j))) r=(B r).eval (v j))
    (h : ℕ) (z : Fin h→ℂ) (j : Fin (c+h)) (r : I) (hr : high r=false) :
    chargedQPTrimerCovectors A B C high n h z F
      (chargedQPGroupColumnDecode n c k e h (Sum.inl (Sum.inl j))) r=
        (B r).eval (chargedQPGroupCenters c h z v j) := by
  induction h with
  | zero => exact hF j r hr
  | succ h ih =>
    refine Fin.cases ?_ ?_ j
    · simp only [chargedQPGroupColumnDecode,chargedQPTrimerCovectors,chargedQPGroupCenters,
        Fin.cases_zero,Fin.cons_succ,Fin.cons_zero,chargedQPMask_low_apply high _ r hr]
    · intro j
      simp only [chargedQPGroupColumnDecode,Fin.cases_succ,chargedQPTrimerCovectors,
        chargedQPGroupCenters,Fin.cons_succ,ih,Fin.tail]

theorem chargedQPGroupCovectors_column_A {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I→ℂ[X]) (high : I→Bool) (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (F : Fin (n+1)→I→ℂ)
    (v : Fin c→ℂ) (b : Fin c→ℝ)
    (hF : ∀ j r,high r=false→F (e.symm (Sum.inl (Sum.inr j))) r=
      (A r).eval (v j)+(b j:ℂ)*(B r).derivative.eval (v j))
    (h : ℕ) (z : Fin h→ℂ) (j : Fin (c+h)) (r : I) (hr : high r=false) :
    chargedQPTrimerCovectors A B C high n h z F
      (chargedQPGroupColumnDecode n c k e h (Sum.inl (Sum.inr j))) r=
        (A r).eval (chargedQPGroupCenters c h z v j)+
          (chargedQPGroupWeights c h b j:ℂ)*(B r).derivative.eval (chargedQPGroupCenters c h z v j) := by
  induction h with
  | zero => exact hF j r hr
  | succ h ih =>
    refine Fin.cases ?_ ?_ j
    · simp only [chargedQPGroupColumnDecode,chargedQPTrimerCovectors,chargedQPGroupCenters,
        chargedQPGroupWeights,Fin.cases_zero,Fin.cons_zero,chargedQPMask_low_apply high _ r hr,chargedQPTrimerLowA] <;> push_cast <;> rfl
    · intro j
      simp only [chargedQPGroupColumnDecode,Fin.cases_succ,chargedQPTrimerCovectors,
        chargedQPGroupCenters,chargedQPGroupWeights,Fin.cons_succ,ih,Fin.tail]

/-- High C columns vanish on lower rows and evaluate actual C on
third-shell rows, at each trimer's own center. -/
theorem chargedQPGroupCovectors_column_C {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I→ℂ[X]) (high : I→Bool) (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (F : Fin (n+1)→I→ℂ)
    (v : Fin k→ℂ)
    (hF : ∀ j r,F (e.symm (Sum.inr j)) r=(if high r then (C r).eval (v j) else 0))
    (h : ℕ) (z : Fin h→ℂ) (j : Fin (k+h)) (r : I) :
    chargedQPTrimerCovectors A B C high n h z F
      (chargedQPGroupColumnDecode n c k e h (Sum.inr j)) r=
        (if high r then (C r).eval (chargedQPGroupCenters k h z v j) else 0) := by
  induction h with
  | zero => exact hF j r
  | succ h ih =>
    refine Fin.cases ?_ ?_ j
    · simp only [chargedQPGroupColumnDecode,chargedQPTrimerCovectors,chargedQPGroupCenters,
        Fin.cases_zero,Fin.cons_succ,Fin.cons_zero,chargedQPMask_high_apply]
    · intro j
      simp only [chargedQPGroupColumnDecode,Fin.cases_succ,chargedQPTrimerCovectors,
        chargedQPGroupCenters,Fin.cons_succ,ih,Fin.tail]

end FQHEResearch
