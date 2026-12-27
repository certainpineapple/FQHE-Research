import FQHEResearch.ChargedB02QPEq6LowMatrixDet

namespace FQHEResearch

/-- Canonical code for pair columns in the order A,B per center;
the grouped order is all B then all A, as in the exact Eq6 matrix. -/
def chargedQPPairColumnCode : (p : ℕ)→Fin (2*p)→(Fin p⊕Fin p)
  | 0,j=>Fin.elim0 j
  | p+1,j=>Fin.cases (Sum.inr 0) (fun k=>Fin.cases (Sum.inl 0)
    (fun t=>match chargedQPPairColumnCode p t with
      | Sum.inl i=>Sum.inl i.succ
      | Sum.inr i=>Sum.inr i.succ) k) j

def chargedQPPairColumnDecode : (p : ℕ)→(Fin p⊕Fin p)→Fin (2*p)
  | 0,Sum.inl j=>Fin.elim0 j
  | 0,Sum.inr j=>Fin.elim0 j
  | p+1,Sum.inl j=>Fin.cases ((0 : Fin (2*p+1)).succ)
      (fun k=>(chargedQPPairColumnDecode p (Sum.inl k)).succ.succ) j
  | p+1,Sum.inr j=>Fin.cases 0
      (fun k=>(chargedQPPairColumnDecode p (Sum.inr k)).succ.succ) j

theorem chargedQPPairColumnDecodeCode (p : ℕ) (i : Fin (2*p)) :
    chargedQPPairColumnDecode p (chargedQPPairColumnCode p i)=i := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ p ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        have he := ih k
        cases hk : chargedQPPairColumnCode p k with
        | inl t =>
          simp only [chargedQPPairColumnCode,Fin.cases_succ,hk,chargedQPPairColumnDecode]
          simpa only [hk] using congrArg (fun x : Fin (2*p)=>x.succ.succ) he
        | inr t =>
          simp only [chargedQPPairColumnCode,Fin.cases_succ,hk,chargedQPPairColumnDecode]
          simpa only [hk] using congrArg (fun x : Fin (2*p)=>x.succ.succ) he

theorem chargedQPPairColumnCodeDecode (p : ℕ) (i : Fin p⊕Fin p) :
    chargedQPPairColumnCode p (chargedQPPairColumnDecode p i)=i := by
  induction p with
  | zero => cases i with
    | inl j => exact Fin.elim0 j
    | inr j => exact Fin.elim0 j
  | succ p ih =>
    cases i with
    | inl j =>
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        simp only [chargedQPPairColumnDecode,Fin.cases_succ,chargedQPPairColumnCode,ih]
    | inr j =>
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        simp only [chargedQPPairColumnDecode,Fin.cases_succ,chargedQPPairColumnCode,ih]

def chargedQPPairColumnEquiv (p : ℕ) : Fin (2*p)≃(Fin p⊕Fin p) where
  toFun:=chargedQPPairColumnCode p
  invFun:=chargedQPPairColumnDecode p
  left_inv:=chargedQPPairColumnDecodeCode p
  right_inv:=chargedQPPairColumnCodeDecode p

/-- Unified physical group column order. A base equivalence labels
the final group block; prefixing h trimers adds low A,B and high C
columns at each center. This handles both pair tail and trimer tail. -/
def chargedQPGroupColumnCode (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) :
    (h : ℕ)→Fin (n+3*h+1)→((Fin (c+h)⊕Fin (c+h))⊕Fin (k+h))
  | 0,i=>e i
  | h+1,i=>Fin.cases (Sum.inl (Sum.inr 0)) (fun j=>Fin.cases
      (Sum.inl (Sum.inl 0)) (fun l=>Fin.cases (Sum.inr 0)
        (fun t=>match chargedQPGroupColumnCode n c k e h t with
          | Sum.inl (Sum.inl a)=>Sum.inl (Sum.inl a.succ)
          | Sum.inl (Sum.inr a)=>Sum.inl (Sum.inr a.succ)
          | Sum.inr a=>Sum.inr a.succ) l) j) i

def chargedQPGroupColumnDecode (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) :
    (h : ℕ)→((Fin (c+h)⊕Fin (c+h))⊕Fin (k+h))→Fin (n+3*h+1)
  | 0,i=>e.symm i
  | h+1,Sum.inl (Sum.inl i)=>Fin.cases ((0 : Fin (n+3*h+3)).succ)
      (fun j=>(chargedQPGroupColumnDecode n c k e h (Sum.inl (Sum.inl j))).succ.succ.succ) i
  | h+1,Sum.inl (Sum.inr i)=>Fin.cases 0
      (fun j=>(chargedQPGroupColumnDecode n c k e h (Sum.inl (Sum.inr j))).succ.succ.succ) i
  | h+1,Sum.inr i=>Fin.cases ((0 : Fin (n+3*h+2)).succ.succ)
      (fun j=>(chargedQPGroupColumnDecode n c k e h (Sum.inr j)).succ.succ.succ) i

theorem chargedQPGroupColumnDecodeCode (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (h : ℕ)
    (i : Fin (n+3*h+1)) :
    chargedQPGroupColumnDecode n c k e h (chargedQPGroupColumnCode n c k e h i)=i := by
  induction h with
  | zero => exact e.symm_apply_apply i
  | succ h ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro l
        refine Fin.cases ?_ ?_ l
        · rfl
        · intro t
          have he := ih t
          cases hk : chargedQPGroupColumnCode n c k e h t with
          | inl a =>
            cases a with
            | inl a =>
              simp only [chargedQPGroupColumnCode,Fin.cases_succ,hk,chargedQPGroupColumnDecode]
              simpa only [hk] using congrArg (fun x : Fin (n+3*h+1)=>x.succ.succ.succ) he
            | inr a =>
              simp only [chargedQPGroupColumnCode,Fin.cases_succ,hk,chargedQPGroupColumnDecode]
              simpa only [hk] using congrArg (fun x : Fin (n+3*h+1)=>x.succ.succ.succ) he
          | inr a =>
            simp only [chargedQPGroupColumnCode,Fin.cases_succ,hk,chargedQPGroupColumnDecode]
            simpa only [hk] using congrArg (fun x : Fin (n+3*h+1)=>x.succ.succ.succ) he

theorem chargedQPGroupColumnCodeDecode (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (h : ℕ)
    (i : (Fin (c+h)⊕Fin (c+h))⊕Fin (k+h)) :
    chargedQPGroupColumnCode n c k e h (chargedQPGroupColumnDecode n c k e h i)=i := by
  induction h with
  | zero => exact e.apply_symm_apply i
  | succ h ih =>
    cases i with
    | inl a =>
      cases a with
      | inl i =>
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j
          simp only [chargedQPGroupColumnDecode,Fin.cases_succ,chargedQPGroupColumnCode,ih]
      | inr i =>
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j
          simp only [chargedQPGroupColumnDecode,Fin.cases_succ,chargedQPGroupColumnCode,ih]
    | inr i =>
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simp only [chargedQPGroupColumnDecode,Fin.cases_succ,chargedQPGroupColumnCode,ih]

def chargedQPGroupColumnEquiv (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (h : ℕ) :
    Fin (n+3*h+1)≃((Fin (c+h)⊕Fin (c+h))⊕Fin (k+h)) where
  toFun:=chargedQPGroupColumnCode n c k e h
  invFun:=chargedQPGroupColumnDecode n c k e h
  left_inv:=chargedQPGroupColumnDecodeCode n c k e h
  right_inv:=chargedQPGroupColumnCodeDecode n c k e h

/-- Base pair tail and terminal trimer are exact finite bijections. -/
def chargedQPPairBaseEquiv (p : ℕ) :
    Fin (2*p+2)≃((Fin (p+1)⊕Fin (p+1))⊕Fin 0) where
  toFun i:=Sum.inl (chargedQPPairColumnCode (p+1) i)
  invFun i:=match i with
    | Sum.inl j=>chargedQPPairColumnDecode (p+1) j
    | Sum.inr j=>Fin.elim0 j
  left_inv i:=chargedQPPairColumnDecodeCode (p+1) i
  right_inv i:=by
    cases i with
    | inl j => exact congrArg Sum.inl (chargedQPPairColumnCodeDecode (p+1) j)
    | inr j => exact Fin.elim0 j

def chargedQPTrimerBaseEquiv : Fin 3≃((Fin 1⊕Fin 1)⊕Fin 1) where
  toFun i:=Fin.cases (Sum.inl (Sum.inr 0))
    (fun j=>Fin.cases (Sum.inl (Sum.inl 0)) (fun _=>Sum.inr 0) j) i
  invFun i:=match i with
    | Sum.inl (Sum.inl _)=>1
    | Sum.inl (Sum.inr _)=>0
    | Sum.inr _=>2
  left_inv i:=by fin_cases i <;> rfl
  right_inv i:=by
    cases i with
    | inl j => cases j with
      | inl k => fin_cases k; rfl
      | inr k => fin_cases k; rfl
    | inr k => fin_cases k; rfl

end FQHEResearch
