import FQHEResearch.ChargedB02PairCovectors

namespace FQHEResearch

/-- Reorder physical interleaved columns [f1,B1,...,fh,Bh,singles]
to left [all f/A centers] and right [all B centers]. -/
def chargedB02ColumnCode (n : ℕ) :
    (h : ℕ)→Fin (chargedB02RemainingCount n h+1)→(Fin (n+h+1) ⊕ Fin h)
  | 0,j=>Sum.inl j
  | h+1,j=>Fin.cases (Sum.inl 0) (fun k=>Fin.cases (Sum.inr 0)
      (fun t=>match chargedB02ColumnCode n h t with
        | Sum.inl i=>Sum.inl i.succ
        | Sum.inr i=>Sum.inr i.succ) k) j

def chargedB02ColumnDecode (n : ℕ) :
    (h : ℕ)→(Fin (n+h+1) ⊕ Fin h)→Fin (chargedB02RemainingCount n h+1)
  | 0,Sum.inl j=>j
  | 0,Sum.inr j=>Fin.elim0 j
  | h+1,Sum.inl j=>Fin.cases 0
      (fun k=>(chargedB02ColumnDecode n h (Sum.inl k)).succ.succ) j
  | h+1,Sum.inr j=>Fin.cases 1
      (fun k=>(chargedB02ColumnDecode n h (Sum.inr k)).succ.succ) j

theorem chargedB02ColumnDecodeCode (n h : ℕ) (i : Fin (chargedB02RemainingCount n h+1)) :
    chargedB02ColumnDecode n h (chargedB02ColumnCode n h i)=i := by
  induction h with
  | zero => rfl
  | succ h ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        have he := ih k
        cases hk : chargedB02ColumnCode n h k with
        | inl t =>
          simp only [chargedB02ColumnCode,Fin.cases_succ,hk,chargedB02ColumnDecode]
          simpa only [hk] using congrArg (fun x : Fin (chargedB02RemainingCount n h+1) => x.succ.succ) he
        | inr t =>
          simp only [chargedB02ColumnCode,Fin.cases_succ,hk,chargedB02ColumnDecode]
          simpa only [hk] using congrArg (fun x : Fin (chargedB02RemainingCount n h+1) => x.succ.succ) he

theorem chargedB02ColumnCodeDecode (n h : ℕ) (i : Fin (n+h+1) ⊕ Fin h) :
    chargedB02ColumnCode n h (chargedB02ColumnDecode n h i)=i := by
  induction h with
  | zero => cases i with
    | inl j => rfl
    | inr j => exact Fin.elim0 j
  | succ h ih =>
    cases i with
    | inl j =>
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        simp only [chargedB02ColumnDecode,Fin.cases_succ,chargedB02ColumnCode,ih]
    | inr j =>
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        simp only [chargedB02ColumnDecode,Fin.cases_succ,chargedB02ColumnCode,ih]

def chargedB02ColumnEquiv (n h : ℕ) :
    Fin (chargedB02RemainingCount n h+1)≃(Fin (n+h+1) ⊕ Fin h) where
  toFun:=chargedB02ColumnCode n h
  invFun:=chargedB02ColumnDecode n h
  left_inv:=chargedB02ColumnDecodeCode n h
  right_inv:=chargedB02ColumnCodeDecode n h

noncomputable def chargedB02LeftCov {a : ℕ} (n : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→(Fin (n+1)→(Fin 2 × Fin a)→ℂ)→
      (Fin (n+h+1)→(Fin 2 × Fin a)→ℂ)
  | 0,_,F=>F
  | h+1,z,F=>Fin.cons (chargedEvalCovector 0 (z 0))
      (chargedB02LeftCov n h (Fin.tail z) F)

theorem chargedB02Column_left {a : ℕ} (n h : ℕ) (z : Fin h→ℂ)
    (F : Fin (n+1)→(Fin 2 × Fin a)→ℂ) (j : Fin (n+h+1)) :
    chargedB02Interleave n h z F (chargedB02ColumnDecode n h (Sum.inl j))=
      chargedB02LeftCov n h z F j := by
  induction h with
  | zero => rfl
  | succ h ih =>
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k
      simp only [chargedB02ColumnDecode,Fin.cases_succ,chargedB02Interleave,Fin.cons_succ,
        chargedB02LeftCov,ih]

theorem chargedB02Column_right {a : ℕ} (n h : ℕ) (z : Fin h→ℂ)
    (F : Fin (n+1)→(Fin 2 × Fin a)→ℂ) (j : Fin h) :
    chargedB02Interleave n h z F (chargedB02ColumnDecode n h (Sum.inr j))=
      chargedB02BasisB (z j) := by
  induction h with
  | zero => exact Fin.elim0 j
  | succ h ih =>
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k
      simp only [chargedB02ColumnDecode,Fin.cases_succ,chargedB02Interleave,Fin.cons_succ,ih,Fin.tail]

end FQHEResearch
