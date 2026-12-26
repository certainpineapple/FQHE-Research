import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

open Equiv Equiv.Perm
open scoped BigOperators

namespace FQHEResearch.JainSlaterFrame

/-- Rows are (j,false)=bar-v row with shift j-1 and
(j,true)=bar-u row with shift j. The label is shift+1. -/
def rowLabel {n : ℕ} (i : Fin n × Bool) : Fin (n+1) :=
  ⟨i.1.val+(if i.2 then 1 else 0), by
    have hi := i.1.isLt
    cases h : i.2 <;> simp [h] <;> omega⟩

/-- A local pair orientation chooses which column of each pair
has the lower displacement. This is the exact output of the
saturated internal-pair theorem. -/
def columnLabel {n : ℕ} (o : Fin n → Equiv.Perm Bool)
    (i : Fin n × Bool) : Fin (n+1) :=
  rowLabel (i.1,o i.1 i.2)

def alignment {n : ℕ} (o : Fin n → Equiv.Perm Bool) :
    Equiv.Perm (Fin n × Bool) := prodCongrRight (fun j => (o j).symm)

/-- Canonical aligning permutation for every actual pair orientation,
with no arbitrary choice of frame. -/
theorem alignment_labels {n : ℕ} (o : Fin n → Equiv.Perm Bool)
    (i : Fin n × Bool) :
    columnLabel o (alignment o i)=rowLabel i := by
  rcases i with ⟨j,b⟩
  change rowLabel (j,o j ((o j).symm b))=rowLabel (j,b)
  rw [Equiv.apply_symm_apply]

/-- Its exact sign is the product of the individual orientation
signs. In particular the fixed lowest-column arrangement supplies
no orientation-dependent factor beyond these pair signs. -/
theorem alignment_sign {n : ℕ} (o : Fin n → Equiv.Perm Bool) :
    sign (alignment o)=∏ j,sign (o j) := by
  unfold alignment
  rw [sign_prodCongrRight]
  apply Finset.prod_congr rfl
  intro j _
  change sign ((o j)⁻¹)=sign (o j)
  exact sign_inv (o j)

/-- Canonical lower/upper row of a given displacement fiber. -/
def lowerRow {n : ℕ} (g : Fin (n+1)) (hg : g.val<n) : Fin n × Bool :=
  (⟨g.val,hg⟩,false)

def upperRow {n : ℕ} (g : Fin (n+1)) (hg : 0<g.val) : Fin n × Bool :=
  (⟨g.val-1,by have h:=g.isLt; omega⟩,true)

theorem lowerRow_label {n : ℕ} (g : Fin (n+1)) (hg : g.val<n) :
    rowLabel (lowerRow g hg)=g := by
  apply Fin.ext
  simp [lowerRow,rowLabel]

theorem upperRow_label {n : ℕ} (g : Fin (n+1)) (hg : 0<g.val) :
    rowLabel (upperRow g hg)=g := by
  apply Fin.ext
  simp [upperRow,rowLabel] <;> omega

/-- No unlisted row can belong to a displacement fiber. -/
theorem rowFiber_cases {n : ℕ} (g : Fin (n+1)) (i : Fin n × Bool)
    (h : rowLabel i=g) :
    (∃ hg : g.val<n,i=lowerRow g hg) ∨
      (∃ hg : 0<g.val,i=upperRow g hg) := by
  rcases i with ⟨i,b⟩
  have hv := congrArg Fin.val h
  have hi := i.isLt
  cases b with
  | false =>
    have he : i.val=g.val := by simpa [rowLabel] using hv
    have hg : g.val<n := by omega
    exact Or.inl ⟨hg,Prod.ext (Fin.ext he) rfl⟩
  | true =>
    have he : i.val+1=g.val := by simpa [rowLabel] using hv
    have hg : 0<g.val := by omega
    refine Or.inr ⟨hg,Prod.ext ?_ rfl⟩
    apply Fin.ext
    change i.val=g.val-1
    omega

def lowerElt {n : ℕ} (g : Fin (n+1)) (hg : g.val<n) :
    {i : Fin n × Bool // rowLabel i=g} :=
  ⟨lowerRow g hg,lowerRow_label g hg⟩

def upperElt {n : ℕ} (g : Fin (n+1)) (hg : 0<g.val) :
    {i : Fin n × Bool // rowLabel i=g} :=
  ⟨upperRow g hg,upperRow_label g hg⟩

/-- Interior fiber has exactly two rows, ordered u(previous pair),
v(current pair), the order in the actual repeatedRowMinor. -/
def middleFiberEquiv {n : ℕ} (g : Fin (n+1)) (hpos : 0<g.val)
    (hlt : g.val<n) : Fin 2 ≃ {i : Fin n × Bool // rowLabel i=g} where
  toFun b := if b=0 then upperElt g hpos else lowerElt g hlt
  invFun i := if i.val.2 then 0 else 1
  left_inv := by
    intro b
    fin_cases b <;> simp [upperElt,lowerElt,upperRow,lowerRow]
  right_inv := by
    intro i
    rcases rowFiber_cases g i.val i.prop with ⟨h,hi⟩|⟨h,hi⟩
    · have he : i=lowerElt g hlt := Subtype.ext hi
      rw [he]
      simp [lowerElt,lowerRow]
    · have he : i=upperElt g hpos := Subtype.ext hi
      rw [he]
      simp [upperElt,upperRow]

/-- Left endpoint of the actual row decomposition is singleton. -/
def leftFiberEquiv (n : ℕ) (hn : 0<n) :
    Fin 1 ≃ {i : Fin n × Bool // rowLabel i=(0 : Fin (n+1))} where
  toFun _ := lowerElt 0 (by exact hn)
  invFun _ := 0
  left_inv := by intro i; fin_cases i; rfl
  right_inv := by
    intro i
    rcases rowFiber_cases 0 i.val i.prop with ⟨h,hi⟩|⟨h,hi⟩
    · exact Subtype.ext hi.symm
    · exact False.elim (by simpa using h)

/-- Right endpoint of the actual row decomposition is singleton. -/
def rightFiberEquiv (n : ℕ) (hn : 0<n) :
    Fin 1 ≃ {i : Fin n × Bool // rowLabel i=(⟨n,Nat.lt_succ_self n⟩ : Fin (n+1))} where
  toFun _ := upperElt ⟨n,Nat.lt_succ_self n⟩ hn
  invFun _ := 0
  left_inv := by intro i; fin_cases i; rfl
  right_inv := by
    intro i
    rcases rowFiber_cases ⟨n,Nat.lt_succ_self n⟩ i.val i.prop with ⟨h,hi⟩|⟨h,hi⟩
    · exact False.elim ((Nat.lt_irrefl n) h)
    · exact Subtype.ext hi.symm

end FQHEResearch.JainSlaterFrame
