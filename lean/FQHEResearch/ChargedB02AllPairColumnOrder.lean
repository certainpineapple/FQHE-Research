import FQHEResearch.ChargedB02QHAllPairReadout
import FQHEResearch.ChargedB02PairCovectors

namespace FQHEResearch

def chargedB02AllColumnCode :
    (h : ℕ)→Fin (chargedB02RemainingCount 0 h)→(Fin h ⊕ Fin h)
  | 0,j=>Fin.elim0 j
  | h+1,j=>Fin.cases (Sum.inl 0) (fun k=>Fin.cases (Sum.inr 0)
      (fun t=>match chargedB02AllColumnCode h t with
        | Sum.inl i=>Sum.inl i.succ
        | Sum.inr i=>Sum.inr i.succ) k) j

def chargedB02AllColumnDecode :
    (h : ℕ)→(Fin h ⊕ Fin h)→Fin (chargedB02RemainingCount 0 h)
  | 0,Sum.inl j=>Fin.elim0 j
  | 0,Sum.inr j=>Fin.elim0 j
  | h+1,Sum.inl j=>Fin.cases (0 : Fin (chargedB02RemainingCount 0 h+1+1))
      (fun k=>(chargedB02AllColumnDecode h (Sum.inl k)).succ.succ) j
  | h+1,Sum.inr j=>Fin.cases ((0 : Fin (chargedB02RemainingCount 0 h+1)).succ)
      (fun k=>(chargedB02AllColumnDecode h (Sum.inr k)).succ.succ) j

theorem chargedB02AllColumnDecodeCode (h : ℕ) (i : Fin (chargedB02RemainingCount 0 h)) :
    chargedB02AllColumnDecode h (chargedB02AllColumnCode h i)=i := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        have he := ih k
        cases hk : chargedB02AllColumnCode h k with
        | inl t =>
          simp only [chargedB02AllColumnCode,Fin.cases_succ,hk,chargedB02AllColumnDecode]
          simpa only [hk] using congrArg (fun x : Fin (chargedB02RemainingCount 0 h) => x.succ.succ) he
        | inr t =>
          simp only [chargedB02AllColumnCode,Fin.cases_succ,hk,chargedB02AllColumnDecode]
          simpa only [hk] using congrArg (fun x : Fin (chargedB02RemainingCount 0 h) => x.succ.succ) he

theorem chargedB02AllColumnCodeDecode (h : ℕ) (i : Fin h ⊕ Fin h) :
    chargedB02AllColumnCode h (chargedB02AllColumnDecode h i)=i := by
  induction h with
  | zero => cases i with
    | inl j => exact Fin.elim0 j
    | inr j => exact Fin.elim0 j
  | succ h ih =>
    cases i with
    | inl j =>
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        simp only [chargedB02AllColumnDecode,Fin.cases_succ,chargedB02AllColumnCode,ih]
    | inr j =>
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        simp only [chargedB02AllColumnDecode,Fin.cases_succ,chargedB02AllColumnCode,ih]

def chargedB02AllColumnEquiv (h : ℕ) :
    Fin (chargedB02RemainingCount 0 h) ≃ (Fin h ⊕ Fin h) where
  toFun:=chargedB02AllColumnCode h
  invFun:=chargedB02AllColumnDecode h
  left_inv:=chargedB02AllColumnDecodeCode h
  right_inv:=chargedB02AllColumnCodeDecode h

noncomputable def chargedB02AllInterleave {a : ℕ} :
    (h : ℕ)→(Fin h→ℂ)→(Fin (chargedB02RemainingCount 0 h)→(Fin 2 × Fin a)→ℂ)
  | 0,_=>Fin.elim0
  | h+1,z=>Fin.cons (chargedEvalCovector 0 (z 0))
      (Fin.cons (chargedB02BasisB (z 0)) (chargedB02AllInterleave h (Fin.tail z)))

theorem chargedB02AllColumn_left {a : ℕ} (h : ℕ) (z : Fin h→ℂ) (j : Fin h) :
    chargedB02AllInterleave (a:=a) h z (chargedB02AllColumnDecode h (Sum.inl j))=chargedEvalCovector 0 (z j) := by
  induction h with
  | zero => exact Fin.elim0 j
  | succ h ih =>
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k
      simp only [chargedB02AllColumnDecode,Fin.cases_succ,chargedB02AllInterleave,Fin.cons_succ,ih,Fin.tail]

theorem chargedB02AllColumn_right {a : ℕ} (h : ℕ) (z : Fin h→ℂ) (j : Fin h) :
    chargedB02AllInterleave (a:=a) h z (chargedB02AllColumnDecode h (Sum.inr j))=chargedB02BasisB (z j) := by
  induction h with
  | zero => exact Fin.elim0 j
  | succ h ih =>
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k
      simp only [chargedB02AllColumnDecode,Fin.cases_succ,chargedB02AllInterleave,Fin.cons_succ,ih,Fin.tail]

theorem chargedB02AllPairChain_covector_eval {a : ℕ} (h : ℕ) (z : Fin h→ℂ)
    (T : (Fin (chargedB02RemainingCount 0 h)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T) :
    chargedB02AllPairChain h z T=chargedB02CovectorEval (chargedB02AllInterleave h z) T := by
  classical
  induction h with
  | zero =>
    rw [chargedB02CovectorEval_explicit]
    simp [chargedB02AllPairChain,chargedB02RemainingCount]
    congr 1
  | succ h ih =>
    let F' := chargedB02AllInterleave (a:=a) h (Fin.tail z)
    let f := chargedEvalCovector (a:=a) 0 (z 0)
    let g := chargedEvalCovector (a:=a) 1 (z 0)
    let B := chargedB02BasisB (a:=a) (z 0)
    let U := chargedContract g (chargedContract f T)
    have hU : chargedTensorAlt U := chargedTensorAlt_contract _ (chargedTensorAlt_contract T hAlt _) _
    have h1 := chargedB02CovectorEval_head (Fin.cons f (Fin.cons B F')) T
    have h2 := chargedB02CovectorEval_head (Fin.cons B F') (chargedContract f T)
    have h3 := congrArg (chargedB02CovectorEval F') (chargedB02_pair_covector_replace (z 0) T hAlt)
    exact (ih (Fin.tail z) U hU).trans (h3.trans (h2.symm.trans h1.symm))

end FQHEResearch
